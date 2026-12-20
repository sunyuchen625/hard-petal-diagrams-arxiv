"""Exercise the hand-off checks on temporary Linux copies of this Git tree.

Mutations and commits are confined to scratch clones. Each Git negative case
is a clean, disposable detached commit, with a fresh file list unless the
case is explicitly about a stale list. Nothing is pushed or fetched.
Proof-log controls are separate from the article gate's mutation count.
"""
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

if not __debug__ or sys.version_info < (3, 10):
    raise SystemExit("Run Python 3.10+ with assertions.")
# Ignore inherited Git redirection, index overrides and global hooks, even in
# children of the verified original inventory.py. Keep source reads optional-lock free.
for key in tuple(os.environ):
    if key.startswith("GIT_"):
        del os.environ[key]
os.environ.update(GIT_OPTIONAL_LOCKS="0", GIT_CONFIG_NOSYSTEM="1",
                  GIT_CONFIG_GLOBAL=os.devnull, GIT_ATTR_NOSYSTEM="1",
                  GIT_NO_REPLACE_OBJECTS="1", GIT_TERMINAL_PROMPT="0",
                  GIT_ALLOW_PROTOCOL="file", GIT_CONFIG_COUNT="3",
                  GIT_CONFIG_KEY_0="core.hooksPath", GIT_CONFIG_VALUE_0=os.devnull,
                  GIT_CONFIG_KEY_1="core.fsmonitor", GIT_CONFIG_VALUE_1="false",
                  GIT_CONFIG_KEY_2="pack.threads", GIT_CONFIG_VALUE_2="1")
os.environ.update(CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1", LEAN_NUM_THREADS="1",
                  PYTHONDONTWRITEBYTECODE="1")
SRC = Path(__file__).resolve().parents[2]
TMP = Path(os.environ["TMPDIR"]).resolve(strict=True)
assert TMP.is_dir() and not TMP.is_relative_to(SRC)
ART = Path("overnight_artifacts")
BASE = ART / "lifecycle"
GATE = BASE / "logs/gate3"
FINAL = BASE / "logs/delivery"
LIST = BASE / "DELIVERY.sha256"
AUX = GATE / "tex-outputs/paper"
GATE_REV = "60f547d3a67b350c07f23136f427c6aed993ade2"


def git(where, *args):
    return sp.check_output(["git", "-c", "core.hooksPath=/dev/null",
                            "-c", "advice.detachedHead=false", "-c", "pack.threads=1",
                            "-c", "core.autocrlf=false", "-c", "core.fileMode=true",
                            "-c", "user.name=Local control", "-c", "user.email=control@example.invalid",
                            "-C", where, *args])


def evaluate(root, entry, needle, *args):
    cmd = [sys.executable, "-I", str(BASE / entry), *[str(p) for p in args]]
    proc = sp.run(cmd, cwd=root, stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
    passed = not needle
    if passed:
        assert proc.returncode == 0 and "[OK]" in proc.stdout, (cmd, proc.stdout[-1800:])
    else:
        assert proc.returncode == 1 and "AssertionError" in proc.stdout and needle in proc.stdout, (
            cmd, needle, proc.returncode, proc.stdout[-1800:])


def check_delivery(root, expected=""):
    assert not git(root, "status", "--porcelain")
    evaluate(root, "verify_delivery.py", expected)


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def rewrite(p, target, sig):
    lines = p.read_text().splitlines()
    indices = [i for i, line in enumerate(lines) if line[66:] == str(target)]
    i, = indices
    assert lines[i][:64] != sig
    lines[i] = sig + "  " + str(target)
    p.write_text("\n".join(lines) + "\n")


def update_list(repo):
    paths = git(repo, "ls-files", "-z").split(b"\0")
    assert paths.pop() == b""
    paths.remove(os.fsencode(LIST))
    # Independent listing via the index and GNU sha256sum on NUL-separated paths.
    result = sp.check_output(["xargs", "-0", "sha256sum", "--"], cwd=repo,
                             input=b"\0".join(sorted(paths)) + b"\0")
    assert result.count(b"\n") == len(paths)
    (repo / LIST).write_bytes(result)
    git(repo, "add", "-f", "--", LIST)


def alter(root, case):
    sealed = root / GATE
    if case == "stale-list":
        p = root / ART / "MORNING_REPORT.md"
        p.write_bytes(p.read_bytes() + b"\n")
        return "Tracked file inventory or bytes differ"
    if case == "extra-aux":
        p = root / AUX / "zh/main.bbl"
        p.rename(p.with_name("other.bbl"))
        return "Wrong auxiliary file set"
    if case == "permute-aux":
        a, b = root / AUX / "main.aux", root / AUX / "supplement.aux"
        aa, bb = a.read_bytes(), b.read_bytes()
        assert aa != bb
        a.write_bytes(bb)
        b.write_bytes(aa)
        return "Wrong archived auxiliary"
    if case == "tracked-aux":
        shutil.copyfile(root / AUX / "main.aux", root / "paper/main.aux")
        return "Output tracking split changed"
    if case == "pdf":
        (root / "paper/main.pdf").write_bytes((root / "paper/supplement.pdf").read_bytes())
        return "Changed generated file"
    if case == "roll-output-seal":
        p = BASE / "visual/en-combined.pdf"
        shutil.copyfile(root / BASE / "visual/zh-combined.pdf", root / p)
        for f in (GATE / "generated.sha256", GATE / "files.sha256", FINAL / "files.sha256"):
            rewrite(root / f, p, digest(root / p))
        return "Original gate record differs"
    if case in ("change-input", "roll-input-seal"):
        p = Path("lean/HardPetal/Basic.lean")
        (root / p).write_bytes((root / p).read_bytes() + b"\n")
        if case == "roll-input-seal":
            for f in (GATE / "inputs.sha256", GATE / "files.sha256", FINAL / "files.sha256"):
                rewrite(root / f, p, digest(root / p))
            return "Original input seal changed"
        return "Changed input"
    if case == "extra-source":
        (root / "paper/unlisted.tex").write_text("% control\n")
        return "assert (out/'inputs.sha256').read_text()==data"
    if case == "executable":
        (root / "lean/HardPetalProofs/verify.sh").chmod(0o644)
        return "Missing executable bit"
    if case == "exit":
        (root / BASE / "logs/gatev3.exit").write_text("1\n")
        return "Original gate record differs"
    if case == "partial-log":
        shutil.copyfile(sealed / "checker.log", sealed / "combined-checker.log")
        return "Gate 3 archive tree differs"
    if case == "stale-document-list":
        shutil.copyfile(sealed / "reports.sha256", root / FINAL / "reports.sha256")
        return "Changed final list"
    if case == "roll-all-documents":
        for line in (sealed / "reports.sha256").read_text().splitlines():
            p = line[66:]
            old = git(root, "show", GATE_REV + ":" + p)
            assert sha256(old).hexdigest() == line[:64]
            (root / p).write_bytes(old)
        for name in ("reports.sha256", "files.sha256"):
            shutil.copyfile(sealed / name, root / FINAL / name)
        return "Final inventory differs from first delivery"
    if case == "peripheral":
        p = root / "paper/verification.log"
        p.write_bytes(p.read_bytes() + b"\n")
        return "Git tree differs from first delivery"
    if case == "zip":
        p = root / BASE / "reviewer/petal-review.zip"
        p.write_bytes(p.read_bytes() + b"\n")
        return "Referee zip differs"
    raise AssertionError(case)


def source_controls():
    cases = ("stale-list", "extra-aux", "permute-aux", "tracked-aux", "pdf",
             "roll-output-seal", "change-input", "roll-input-seal", "extra-source",
             "executable", "exit", "partial-log", "stale-document-list",
             "roll-all-documents", "peripheral", "zip")
    for i, case in enumerate(cases, 1):
        with TemporaryDirectory(prefix="test-petal-tree.", dir=TMP) as name:
            root = Path(name) / "scratch"
            git(name, "clone", "--quiet", "--local", "--no-hardlinks", "--", SRC, root)
            git(root, "checkout", "--quiet", "--detach", "HEAD")
            assert git(root, "rev-parse", "--abbrev-ref", "HEAD").strip() == b"HEAD"
            assert git(root, "rev-parse", "HEAD") == git(SRC, "rev-parse", "HEAD")
            assert not git(root, "status", "--porcelain")
            expected = alter(root, case)
            git(root, "add", "-f", "-A", "--", ".")
            if case != "stale-list":
                update_list(root)
            git(root, "commit", "--quiet", "--no-gpg-sign", "-m", "Disposable check " + case)
            check_delivery(root, expected)
            print("[REJECTED]", i, case, expected, flush=True)
    print("[OK]", len(cases), "detached negative cases. The last 15 recomputed the whole list.")


def receipts_controls():
    reader = "read_receipts.py"
    evaluate(SRC, reader, "", GATE)
    evaluate(SRC, reader, "repeated directory", GATE, GATE / ".." / "gate3")
    print("[REJECTED] alias to same directory")
    cases = (
        ("layer", "layers.log", "layer 3 255082 e0bc", "layer 3 255082 d0bc", "layer digests"),
        ("conflict", "layers.log", "cpp 934491 ", "cpp 934491 conflict\ncpp 934491 ", "AssertionError: cpp"),
        ("duplicate-control", "extra-proofs.log", "drop import manifest.",
         "substitute import manifest.", "control names"),
        ("contract", "extra-proofs.log", "[OK] Contract calls", "Contract calls", "control names"),
        ("joint", "combined-checker.log", "KnotAudit", "OtherAudit", "AssertionError: ('KnotAudit'"),
        ("core", "checker.log", "HardPetal", "Other", "AssertionError: ('HardPetal'"),
        ("last", "extras/fresh.log", "CompletePetalAudit", "Other", "replaying CompletePetalAudit"),
        ("native", "decls/native.tsv", "third_checked", "xthird_checked", "assert sorted(a+"),
        ("ordinary-name", "extras/axioms.log", "THM HardPetal.Fixed.rigid_setup #",
         "THM HardPetal.Fixed.rigid_setup_v2 #", "theorem identity or dependency row differs"),
        ("foreign", "extras/axioms.log", "THM HardPetal.Fixed.rigid_setup #[propext,",
         "THM HardPetal.Fixed.rigid_setup #[custom,", "AssertionError: ('HardPetal.Fixed.rigid_setup'"),
    )
    with TemporaryDirectory(prefix="test-petal-logs.", dir=TMP) as name:
        path = Path(name) / "evidence"
        shutil.copytree(SRC / GATE, path)
        evaluate(SRC, reader, "", path)
        for case, filename, old, new, why in cases:
            p = path / filename
            data = p.read_bytes()
            assert old.encode() in data, (case, filename, old)
            p.write_bytes(data.replace(old.encode(), new.encode(), 1))
            evaluate(SRC, reader, why, path)
            print("[REJECTED]", case, why, flush=True)
            p.write_bytes(data)
        evaluate(SRC, reader, "", path)
    print("[OK]", len(cases) + 1, "proof-log controls with positive checks before and after.")


if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("Run with no arguments in the clean Git release.")
    rev = git(SRC, "rev-parse", "HEAD")
    print("Source revision", rev.decode().strip(), flush=True)
    check_delivery(SRC)
    print("[OK] Positive delivery check before controls.", flush=True)
    source_controls()
    receipts_controls()
    assert rev == git(SRC, "rev-parse", "HEAD")
    check_delivery(SRC)
    print("[OK] Positive delivery check after controls.", flush=True)
