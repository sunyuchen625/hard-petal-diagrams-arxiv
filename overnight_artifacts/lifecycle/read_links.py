"""Offline cross-reference checks for the author dossier, using Python 3.10+.

Only inline Markdown destinations in the named sources are inspected.
For external links this checks URL syntax, not live content or priority.
For local links check exact paths, nonempty target lines and PDF page
ranges. Check table widths, refusal references and the ledger of IDs.
"""
from collections import Counter
from pathlib import Path
import os
import re
import subprocess as sp
import sys
from urllib.parse import unquote, urlsplit

import pymupdf as fitz

if not __debug__ or sys.version_info < (3, 10) or len(sys.argv) != 1:
    raise SystemExit("Run without arguments or optimization under Python 3.10+.")
root = Path(__file__).resolve().parents[2]
art = Path("overnight_artifacts")
base = art / "lifecycle"
ledger = base / "REVIEW_LEDGER.md"
rejected = art / "REJECTED_PROPOSALS.md"
env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
env.update(GIT_OPTIONAL_LOCKS="0", GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)
tracked = sp.check_output(["git", "-C", root, "ls-tree", "-r", "-z", "--name-only", "HEAD"],
                          env=env).decode().split("\0")
assert tracked.pop() == ""
paths = set(map(Path, tracked))
documents = {Path(line[66:]) for line in (root / base / "logs/gate3/reports.sha256").read_text().splitlines()}
documents -= {art / "01_AUDIT_REPORT.md", art / "02_VERIFICATION_LOG.md"}
assert len(documents) == 9 and {ledger, rejected} <= documents
documents |= {p for p in paths if p.is_relative_to(base) and p.name == "README.md"}
documents.update(map(Path, ("README.md", "submission/SUBMISSION_PACKAGE.md",
                             "lean/HardPetalProofs/README.md")))
assert documents <= paths and len(documents) >= 20
text = (root / ledger).read_text()
agent = re.compile(r"/root/([a-z0-9_]+)")
keys = [a for l in text.splitlines() if l.startswith("## ") for a in agent.findall(l)]
ids = set(keys)
assert ids == set(agent.findall(text)) and len(ids) == len(keys) >= 200
href = re.compile(r"\]\(([^)\s]+)\)")
rows, counts, external = [], Counter(), set()
reviewers = set()
for path in sorted(documents):
    data = (root / path).read_text()
    refs = set(agent.findall(data)) - {"autodl"}
    assert refs <= ids, (path, refs - ids)
    width = None
    for n, line in enumerate(data.splitlines(), 1):
        if line.startswith("|"):
            cols = len(re.findall(r"(?<!\\)\|", line))
            if width is None:
                counts["tables"] += 1
                width = cols
            assert cols == width and cols > 1, (path, n, width, cols)
        else:
            width = None
        if path == rejected and re.match(r"^\|R[0-9]+\|", line):
            idx, claim, evidence, names = line.strip("|").split("|")
            assert idx == f"R{len(rows)+1:02d}" and claim and evidence, (idx, n)
            names = href.sub("", names)
            tags = re.findall(r"[a-z][a-z0-9_]*[0-9]+", names)
            assert tags and set(tags) <= ids, (idx, tags)
            rows.append(idx)
            reviewers.update(tags)
        for address in href.findall(line):
            link = urlsplit(address)
            if link.scheme:
                assert link.scheme in ("http", "https") and link.hostname, (path, n, address)
                external.add(address)
                counts["external"] += 1
                continue
            assert not link.query and not link.netloc, address
            target = ((root / path).parent / unquote(link.path)).resolve() if link.path else root / path
            key = target.relative_to(root)
            if target.is_dir():
                assert any(p.is_relative_to(key) for p in paths), (path, n, address)
            else:
                assert key in paths and target.is_file() and target.stat().st_size > 0, (path, n, address)
            counts["local"] += 1
            marker = unquote(link.fragment)
            if not marker:
                continue
            if re.fullmatch("L[1-9][0-9]*", marker):
                num = int(marker[1:])
                lines = target.read_bytes().splitlines()
                assert num <= len(lines) and lines[num-1].strip(), (path, n, address)
                counts["target lines"] += 1
            elif re.fullmatch("page=[1-9][0-9]*", marker):
                assert key.suffix == ".pdf", key
                with fitz.open(target) as doc:
                    assert int(marker.split("=")[1]) <= len(doc), (path, n, address)
                counts["PDF pages"] += 1
            else:
                raise AssertionError((path, n, marker))
assert len(rows) >= 91 and "R91" in rows
print("Markdown documents", len(documents), "ledger headings by ID", len(ids))
print("Distinct reviewers cited in", rows[0], "through", rows[-1], len(reviewers))
print("Link occurrences and table starts", dict(counts))
print("Distinct external destinations including fragments", len(external), "not fetched here")
print("[OK] Local references, line and page ranges, table widths and rejection IDs.")
