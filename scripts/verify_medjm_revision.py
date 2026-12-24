"""Check the R3 text-only delta against R2's full Lean replay.

Run from a repository checkout. No Lean build is performed here. For a
new kernel replay use the command in LEAN_CHECKS.md. These comparisons
detect drift in the sources, displays, declarations and proof references.
They do not decide whether two natural-language proofs are equivalent.
"""
from hashlib import sha256
import lzma
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "overnight_artifacts/medjm-lean"
ARCHIVE = REPORT / "verification"
REPLAY = REPORT / "publication/replay"
R2_INPUTS = "33d4248ab76a306b2653fad1186c31b22740a765ae904ee4f03bf598a74639b0"
R2_DISPLAYS = "e4c3321c1e4fa870b040385fa1de47cf24182cf30340b9bb3ecc3634b9b980da"
# Digests of the published R3 files at fa85b6b6e37568dc4b4515466a310c73dfc08b58
# excluding the author declarations and the S1 methods paragraph only.
R3_TEXT = {
    "paper/main.tex": (r"\paragraph{Author contributions.}", r"\bibliographystyle{amsplain}",
                        "70e1aa51d53b264cdb1eab64476e6017ae60c84df9cb44a2745bbdfa57a392d3"),
    "paper/zh/main.tex": (r"\paragraph{作者贡献}", r"\bibliographystyle{amsplain}",
                           "69bf8db6f0be4468550f863c665abf69f7b6ef53af455f91cc7c95572490a30d"),
    "paper/supplement.tex": (r"\emph{Computational methods and AI assistance.}", r"\section{Edge sums for the unknot construction}",
                              "35e85d98d6c01df124dc904106fc240486b83438d33251934f2f025addcc7cad"),
    "paper/zh/supplement.tex": (r"\emph{计算方法与人工智能辅助。}", r"\section{平凡结构造中的边高度和}",
                                 "48b428597072bbba1fcc262b717efc22e3abd173e34b2e33afa26fc93bd6166c"),
}
# R2 text outside both the proof passage and the author declarations.
PASSAGES = {
    "paper/main.tex": ("The circular dinner-table expansion", r"\emph{Finite bounds.}",
                       "4e63b5c71402ce597daed3f7bd107b01dbda1487aa5068392dee243a925f9452"),
    "paper/zh/main.tex": ("圆桌问题的展开式", r"\emph{有限界。}",
                          "c84270875b0d76ce81ae3e8f43990196ca328d2724f8a6a38cd4a061975d1791"),
}


def digest(data):
    return sha256(data).hexdigest()


def check_text(file, limits):
    first, last, expected = limits
    text = (ROOT / file).read_text()
    assert text.count(first) == text.count(last) == 1
    text = text[:text.index(first)] + text[text.index(last):]
    assert digest(text.encode()) == expected, file
    print(file, "unchanged from published R3 outside declarations or S1 methods")
    if file not in PASSAGES:
        return
    first, last, expected = PASSAGES[file]
    assert text.count(first) == text.count(last) == 1
    assert digest((text[:text.index(first)] + text[text.index(last):]).encode()) == expected
    section = text.split(r"\label{thm:petaluma}", 1)[1].split(r"\end{proof}", 1)[0]
    displays = re.findall(r"\\\[(.*?)\\\]", section, re.S)
    assert len(displays) == 11
    # Only the single-chord sum has changed its dummy slot count from m to ell.
    assert sum(r"\ell" in line for line in displays) == 1
    assert displays[-2].count(r"\ell") == 3
    displays[-2] = displays[-2].replace(r"\ell", "m")
    normalized = "\n".join(re.sub(r"\s+", "", line) for line in displays)
    assert digest(normalized.encode()) == R2_DISPLAYS, file
    print(file, "R2 comparison outside declarations: changes confined to Section 5 proof, 11 displays agree modulo slot notation")


def manifest(data):
    entries = {}
    for line in data.decode().splitlines():
        value, name = line.split("  ")
        assert name not in entries
        entries[name] = value
    return entries


def check_sources(work):
    baseline = (REPLAY / "sources.sha256").read_bytes()
    assert digest(baseline) == R2_INPUTS
    old = manifest(baseline)
    checker = runpy.run_path(str(ROOT / "lean/check-medjm.py"))
    core, extension = checker["inventory"](False)
    paths = checker["input_list"](core | extension, True, True)
    inputs = checker["hashes"](paths).encode()
    current = manifest(inputs)
    assert len(current) == 859 and current.keys() == old.keys()
    assert {name for name in current if current[name] != old[name]} == R3_TEXT.keys()
    assert len(core | extension) == 823
    print("R2 replay inputs vs current: 855 identical, only the four TeX sources changed")
    print("All 823 Lean modules, comparison programs and certificates byte-identical")
    zip_path = REPORT / "medjm-lean.zip"
    assert digest(zip_path.read_bytes()) == (REPORT / "packaging.log").read_text().splitlines()[-1].split()[0]
    with ZipFile(zip_path) as bundle:
        prefix = "medjm-lean/"
        assert bundle.testzip() is None
        assert bundle.namelist() == sorted(prefix + k for k in [*current, "review-inputs.sha256", "README.md"])
        assert bundle.read(prefix + "review-inputs.sha256") == inputs
        assert bundle.read(prefix + "README.md") == (ROOT / "LEAN_CHECKS.md").read_bytes()
        for name in current:
            blob = bundle.read(prefix + name)
            assert blob == (ROOT / name).read_bytes()
            target = work / "checked" / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(blob)
    (work / "sources.sha256").write_bytes(inputs)
    print("Bundle contents and manifest verified", digest(zip_path.read_bytes()))
    for file, limits in R3_TEXT.items():
        check_text(file, limits)


def read_evidence(work):
    assert all((REPLAY / name).read_text().strip() == "0" for name in ("exit-code.txt", "post-exit.txt"))
    assert "fresh replay True, historical comparison True, article True" in (REPLAY / "success.txt").read_text()
    for name, value in manifest((REPLAY / "report.sha256").read_bytes()).items():
        source = (REPLAY if name == "ReplayScope.log" else ARCHIVE) / name
        data = source.read_bytes() if source.exists() else lzma.decompress(Path(str(source) + ".xz").read_bytes())
        assert digest(data) == value, name
        (work / name).write_bytes(data)
    # The historical inventory comparison in crosscheck.py uses this original pair.
    (work / "legacy").mkdir()
    with tarfile.open(ARCHIVE / "logs.tar.xz", "r:xz") as bundle:
        for name in ("legacy/native.tsv", "legacy/declarations.tsv"):
            (work / name).write_bytes(bundle.extractfile(name).read())
    print("Reading archived kernel evidence and running the current article checks from the unpacked ZIP")
    cert = work / "checked/lean/cert"
    for script, args, expected in [
        (cert / "claims.py", [], REPORT / "publication/current-claims.log"),
        (cert / "article.py", [], REPLAY / "article.log"),
        (cert / "article_controls.py", [], REPLAY / "mutations.log"),
        (cert / "routes.py", [work], REPLAY / "routes.log"),
        (ARCHIVE / "crosscheck.py", [work], REPLAY / "crosscheck.log"),
    ]:
        out = subprocess.check_output([sys.executable, "-I", str(script), *args], cwd=work / "checked")
        assert out == expected.read_bytes(), script.name
        print(script.name, out.decode().splitlines()[-1])
    assert (work / "links.tsv").read_bytes() == (ARCHIVE / "links.tsv").read_bytes()
    routes = runpy.run_path(str(cert / "routes.py"))
    edges, thms = routes["graph"](work / "References.tsv", work / "Dependencies.log")
    closure = routes["trace"]("HardPetal.Article.theorem51", edges)
    for target in ("Lengths.theorem51_AB", "Lengths.theorem51_R", "Orbit.theorem51_D",
                   "Chance.theorem51_C", "theorem51_finite", "Lengths.tail_sum", "Orbit.pair_cost",
                   "Orbit.second_weight", "Orbit.exit_expansion", "Chance.small_side_bound",
                   "Lengths.large_cost", "Orbit.exceptional", "Series.total_single",
                   "Series.distant_clear", "Series.total_double", "Series.correction",
                   "Flow.direct", "Flow.duplicates", "Orbit.sm_mark", "Chance.tv"):
        name = "PetalProbability." + target
        assert name in closure and name in thms, name
        print("5.1 body reference", name)
    for target in ("Orbit.conditional_involution", "Chance.cover_limit"):
        name = "PetalProbability." + target
        assert name in thms
        print("Separately proved", name)
    print("All R3 text checks and R2 proof-evidence comparisons passed. No new kernel run.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Require assertions")
    with TemporaryDirectory() as directory:
        root = Path(directory)
        check_sources(root)
        read_evidence(root)
