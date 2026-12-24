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
# Hash the concatenation of the portions outside the edited proof passage.
PASSAGES = {
    "paper/main.tex": ("The circular dinner-table expansion", r"\emph{Finite bounds.}",
                       "968c57fe7d33816292dee8447f567358e40508f6711e1a2ed2297aaf8ef64aae"),
    "paper/zh/main.tex": ("圆桌问题的展开式", r"\emph{有限界。}",
                          "b002c43964d941007eb43b785841125c20b1d81ce3260ec1c94aa73717e4ea3c"),
}


def digest(data):
    return sha256(data).hexdigest()


def check_text(file, limits):
    first, last, expected = limits
    text = (ROOT / file).read_text()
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
    print(file, "unchanged outside Section 5 proof passage, 11 displays agree modulo slot notation")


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
    assert {name for name in current if current[name] != old[name]} == PASSAGES.keys()
    assert len(core | extension) == 823
    print("R2 replay inputs vs current: 857 identical, only the English and Chinese main TeX changed")
    print("All 823 Lean modules, comparison programs, certificates and both supplements byte-identical")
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
    for file, limits in PASSAGES.items():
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
