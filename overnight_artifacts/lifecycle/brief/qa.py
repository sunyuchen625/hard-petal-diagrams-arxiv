"""Check the author brief. With --attach, finish the XeLaTeX PDF first."""
import hashlib
from pathlib import Path
import re
import runpy
import subprocess as sp
import sys
import unicodedata

import pymupdf
from pdfminer.high_level import extract_text
from pypdf import PdfReader

if not __debug__:
    raise SystemExit("Turn on assertions.")

BASE = Path(__file__).resolve().parents[3]
URLS = [
    "https://arxiv.org/pdf/2610.01596#page=11",
    "https://link.springer.com/journal/9/aims-and-scope",
    "https://link.springer.com/journal/9/submission-guidelines",
    "https://www.springernature.com/gp/policies/editorial-policies/using-ai-in-research",
]


def run(*args):
    return sp.check_output(args, text=True)


def attach(path):
    log = path.with_name("morning.log").read_text()
    assert "Output written on morning.pdf (1 page" in log
    for tag in ("Overfull", "Underfull", "Missing character", "LaTeX Warning",
                "LaTeX Font Warning", "Package hyperref Warning", "undefined references"):
        assert tag not in log, tag
    print("[OK] One-page log, boxes, glyphs, references.")
    cmap = Path(run("kpsewhich", "--format=cmap", "Adobe-GB1-UCS2").strip()).read_bytes()
    assert b"/CMapName /Adobe-GB1-UCS2" in cmap and b"/Supplement 5" in cmap
    print("Adobe-GB1-UCS2", hashlib.sha256(cmap).hexdigest())
    runpy.run_path(str(BASE / "scripts/embed_gb1.py"))["attach"](path, cmap)


def check(path):
    print(run("pdfinfo", path))
    fonts = run("pdffonts", path)
    print(fonts)
    lines = fonts.splitlines()[2:]
    assert len(lines) >= 10 and "CMSY10" in fonts and "Fandol" in fonts
    assert all(row.split()[-5:-2] == ["yes", "yes", "yes"] for row in lines)
    reader = PdfReader(path, strict=True)
    with pymupdf.open(path) as doc:
        assert len(doc) == len(reader.pages) == 1
        p = doc[0]
        assert abs(p.rect.width - 595.28) < 1 and abs(p.rect.height - 841.89) < 1
        links = sorted(p.get_links(), key=lambda l: l["from"].x0)
        assert [l["uri"] for l in links] == URLS
        for i, link in enumerate(links):
            r = link["from"]
            assert r in p.rect and r.y0 > 760 and not r.is_empty
            assert not any(r.intersects(other["from"]) for other in links[:i])
            print("Live URI annotation", r, link["uri"])
        words = p.get_text("words")
        assert len(words) > 100 and all(pymupdf.Rect(w[:4]) in p.rect for w in words)
        print("[OK] A4, four separate footer destinations, all words in page.")
        for engine, output in [
            ("Poppler", run("pdftotext", path, "-")),
            ("PyMuPDF", p.get_text()),
            ("pdfminer.six", extract_text(path)),
            ("pypdf", reader.pages[0].extract_text()),
        ]:
            text = "".join(unicodedata.normalize("NFKC", output).split())
            for token in ("花瓣图的化简障碍", "投稿前晨报", "39faee4", "6cc38bd",
                          "60f547d", "指定最小词", "任意指定词", "两种精确峰值",
                          "934,491", "作者", "REJECTED_PROPOSALS.md",
                          "025381746", "024681735", "15分钟抽检", "研究政策"):
                assert token in text, (engine, token)
            for bad in ("??", "\ufffd", "\x00", "(cid:"):
                assert bad not in text, (engine, bad)
            print("[OK]", engine, "sentinels", len(text), "normalized nonspace characters")


if __name__ == "__main__":
    if len(sys.argv) not in (2, 3) or sys.argv[2:] not in (["--attach"], []):
        raise SystemExit("Usage: python3 -I qa.py file.pdf [--attach]")
    pdf_file = Path(sys.argv[1]).resolve(strict=True)
    if len(sys.argv) == 3:
        assert not pdf_file.is_relative_to(BASE)
        attach(pdf_file)
    check(pdf_file)
