"""Check the delivered branch and repeat the sealed-output inspection.

Run with python3 -I in the complete, clean Git checkout on Linux. This is
an integrity check for a known revision, not a rebuild or an authentication
mechanism. It never writes a report, a checksum or TeX output into that tree.
"""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory


if not __debug__ or sys.version_info < (3, 10):
    raise SystemExit("Use Python 3.10 or later with assertions enabled.")

ROOT = Path(__file__).resolve().parents[2]
AR = Path("overnight_artifacts")
BASE = AR / "lifecycle"
RUN = BASE / "logs/gate3"
ORIGINAL = RUN / "tex-outputs"
FINAL = BASE / "logs/delivery"
WHOLE = BASE / "DELIVERY.sha256"
REFERENCE = "39faee44fa77212e5dad9484d391022c863cf753"
GATE_REV = "60f547d3a67b350c07f23136f427c6aed993ade2"
ARCHIVE = "38fd7bb864f81aa9af222e93155bb74dee191aae"
ARCHIVED_TREE = "7300889c3c549b988f54c82efc52e7729acc8bff"
INPUTS = "bbd54e95f7a188ae1628a627499f411575984fca230c1e10a3a46e2533d647be"
ZIP = "075e19458ba866e4d559001cba23d457a0fc291e885e75159724c0482f0093d2"
RUN_DIGESTS = {
    "gatev3": "006d2080200df25cb28f91a174cecd721d6bf510f27960812f0d0705cd166dfd",
    "gatev3.exit": "9a271f2a916b0b6ee6cecb2426f0b3206ef074578be55d9bc94f6f3fe3ab86aa",
    "gate3/generated.sha256": "7eba51deb32e646d59237f7cc10016bb7f5ca606c29d07089f312987fa1eb744",
    "gate3/files.sha256": "ad949bb38e4041ec924e49de02c8970654357095ec0fa885189be72b8f4d4113",
    "gate3/reports.sha256": "a58c5e3703bed7df69ae5cab81ae1cf28b4c37bc51f6e4fdb0d5471cdfa1dcad",
}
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
os.environ.update(CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1",
                  LEAN_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")


def git(folder, *args):
    return sp.check_output(["git", "-c", "core.hooksPath=/dev/null",
                            "-c", "core.autocrlf=false", "-c", "pack.threads=1",
                            "-C", str(folder), *args])


def digest(file):
    h = hashlib.sha256()
    with file.open("rb") as stream:
        for chunk in iter(lambda: stream.read(262144), b""):
            h.update(chunk)
    return h.hexdigest()


def safe_name(raw):
    assert re.fullmatch(rb"[a-zA-Z0-9._/-]+", raw), raw
    value = Path(raw.decode("ascii"))
    assert not value.is_absolute() and ".." not in value.parts and value.parts, raw
    assert value.as_posix().encode() == raw and ".git" not in value.parts, raw
    return value


def tracked(root):
    items = git(root, "ls-tree", "-rz", "HEAD").split(b"\0")
    assert items.pop() == b""
    paths = set()
    must_run = {Path("lean/HardPetalProofs/verify.sh"), Path("scripts/verify_overnight_gate.sh")}
    for item in items:
        info, name = item.split(b"\t", 1)
        mode, kind, _ = info.split()
        assert mode in (b"100644", b"100755") and kind == b"blob", info
        value = safe_name(name)
        assert value not in paths
        if value in must_run:
            assert mode == b"100755" and os.access(root / value, os.X_OK), ("Missing executable bit", value)
        paths.add(value)
    assert must_run <= paths
    return paths


def regular(root, path):
    # A file or any of its ancestors below the repository may not be a link.
    p = root
    for name in path.parts:
        p = p / name
        assert not p.is_symlink(), p
    assert p.is_file(), p
    return p


def manifest(root, paths):
    return b"".join((digest(regular(root, p)) + "  " + p.as_posix() + "\n").encode()
                    for p in sorted(paths, key=lambda p: p.as_posix()))


def parse(file, count):
    result = {}
    data = file.read_bytes()
    assert data.endswith(b"\n")
    for row in data[:-1].split(b"\n"):
        assert re.fullmatch(rb"[a-f0-9]{64}  [a-zA-Z0-9._/-]+", row), file
        p = safe_name(row[66:])
        assert p not in result, (file, p)
        result[p] = row[:64].decode("ascii")
    assert len(result) == count, (file, len(result), count)
    return result


def auxiliary():
    result = set()
    for lang in (Path("paper"), Path("paper/zh")):
        for title in ("main", "supplement"):
            result.update(lang / f"{title}.{ext}" for ext in ("aux", "blg", "log"))
            if lang.name == "zh":
                result.add(lang / f"{title}.bbl")
    for title in ("main", "supplement"):
        result.update(AR / "diff" / f"diff_{title}.{ext}" for ext in ("bbl", "blg", "log"))
    for title in ("initial-cover-letter", "title-page-and-declarations"):
        result.add(Path("submission") / f"{title}.log")
    assert len(result) == 22
    return result


def restore(root, paths, output):
    aux = auxiliary()
    assert set(output) - paths == aux and len(set(output) & paths) == 17, "Output tracking split changed"
    assert {p.relative_to(ORIGINAL) for p in paths if p.is_relative_to(ORIGINAL)} == aux, "Wrong auxiliary file set"
    for p in sorted(aux):
        source = regular(root, ORIGINAL / p)
        assert digest(source) == output[p], ("Wrong archived auxiliary", p)
        for parent in p.parents:
            assert (root / parent).is_dir() and not (root / parent).is_symlink(), p
        target = root / p
        with source.open("rb") as inp, target.open("xb") as out:
            shutil.copyfileobj(inp, out)
    for p, h in output.items():
        assert digest(regular(root, p)) == h, ("Changed generated file", p)


def inspect(root, out, paths):
    assert digest(root / RUN / "inputs.sha256") == INPUTS, "Original input seal changed"
    for p, h in RUN_DIGESTS.items():
        assert digest(regular(root, BASE / "logs" / p)) == h, ("Original gate record differs", p)
    assert digest(root / BASE / "reviewer/petal-review.zip") == ZIP, "Referee zip differs"
    assert (root / BASE / "logs/gatev3.exit").read_bytes() == b"0\n"
    for name, count in (("inputs", 283), ("generated", 39)):
        p = root / RUN / (name + ".sha256")
        values = parse(p, count)
        if name == "inputs":
            for entry, h in values.items():
                assert entry in paths and digest(regular(root, entry)) == h, ("Changed input", entry)
        else:
            restore(root, paths, values)
        shutil.copyfile(p, out / p.name)
    git(root, "merge-base", "--is-ancestor", GATE_REV, ARCHIVE)
    old = parse(root / RUN / "reports.sha256", 11)
    for path, h in old.items():
        stream = git(root, "show", GATE_REV + ":" + path.as_posix())
        assert hashlib.sha256(stream).hexdigest() == h, ("Original document", path)
    print("[OK] Eleven original documents verified against", GATE_REV, flush=True)
    # The original finish routine verifies the frozen inputs, outputs,
    # source history, required report tokens, references and local links.
    sp.run([sys.executable, "-I", str(BASE / "checks/inventory.py"), "finish", str(out)],
           cwd=root, check=True)
    for name, count in (("reports", 11), ("files", 333)):
        file = out / (name + ".sha256")
        parse(file, count)
        assert file.read_bytes() == (root / FINAL / file.name).read_bytes(), ("Changed final list", name)
    assert not git(root, "status", "--porcelain"), "The replay changed a tracked file."
    git(root, "merge-base", "--is-ancestor", ARCHIVE, "HEAD")
    for rev in (ARCHIVE, "HEAD"):
        assert git(root, "rev-parse", rev + ":" + RUN.as_posix()).decode().strip() == ARCHIVED_TREE, (
            "Gate 3 archive tree differs", rev)
    # Eleven documents are listed in the report inventory.
    # Guard against replacing the documents *and* rolling both inventories back together.
    seals = git(root, "log", "--first-parent", "--format=%H", "--diff-filter=A", "HEAD",
                "--", str(FINAL / "reports.sha256")).decode().splitlines()
    assert len(seals) == 1, ("Expected one original document inventory", seals)
    origin = seals[0]
    git(root, "merge-base", "--is-ancestor", ARCHIVE, origin)
    for path in ("reports.sha256", "files.sha256"):
        assert git(root, "show", origin + ":" + (FINAL / path).as_posix()) == (out / path).read_bytes(), (
            "Final inventory differs from first delivery", path)
    print("[OK] Entire gate archive matches", ARCHIVE, "and final document inventory matches", origin)
    print("[OK] 283 inputs, 39 original outputs including 22 restored, 11 final documents.")


def clean(root):
    assert not git(root, "status", "--porcelain"), "Use a clean Git checkout."
    assert git(root, "rev-parse", "HEAD").strip()
    git(root, "merge-base", "--is-ancestor", REFERENCE, "HEAD")
    return git(root, "rev-parse", "HEAD").strip()


def main():
    if len(sys.argv) > 1:
        raise SystemExit("Run with no arguments from a clean, complete revision.")
    head = clean(ROOT)
    paths = tracked(ROOT)
    assert WHOLE in paths, "Missing the complete inventory."
    contents = regular(ROOT, WHOLE).read_bytes()
    assert contents == manifest(ROOT, paths - {WHOLE}), "Tracked file inventory or bytes differ."
    print("Revision", head.decode(), "SHA256 of delivery manifest", hashlib.sha256(contents).hexdigest())
    print("All", len(paths) - 1, "other tracked regular files match.", flush=True)
    if not os.environ.get("TMPDIR"):
        raise SystemExit("Set TMPDIR to an existing private scratch directory outside the checkout.")
    tmp = Path(os.environ["TMPDIR"]).resolve(strict=True)
    assert tmp.is_dir() and not tmp.is_relative_to(ROOT), "Use a private scratch directory outside the tree."
    with TemporaryDirectory(prefix="petal-delivery.", dir=tmp) as scratch:
        checkout = Path(scratch) / "checkout"
        git(scratch, "clone", "--local", "--no-hardlinks", "--quiet", "--", str(ROOT), str(checkout))
        assert clean(checkout) == head and tracked(checkout) == paths
        assert regular(checkout, WHOLE).read_bytes() == contents
        assert manifest(checkout, paths - {WHOLE}) == contents
        inspect(checkout, Path(scratch), paths)
    assert clean(ROOT) == head and regular(ROOT, WHOLE).read_bytes() == contents
    assert manifest(ROOT, paths - {WHOLE}) == contents
    # Also detect a mode-only change or an update to material outside the 333 entries.
    first = git(ROOT, "log", "--first-parent", "--format=%H", "--diff-filter=A", "HEAD",
                "--", str(WHOLE)).decode().splitlines()
    assert len(first) == 1, ("Expected one whole-tree inventory", first)
    assert git(ROOT, "rev-parse", first[0] + "^{tree}") == git(ROOT, "rev-parse", "HEAD^{tree}"), (
        "Git tree differs from first delivery", first[0])
    print("[OK] Complete checkout rechecked after the temporary replay.")


if __name__ == "__main__":
    main()
