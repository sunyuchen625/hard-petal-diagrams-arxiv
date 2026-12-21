"""Cross-read the --article --history --fresh --keep output of check-medjm.py."""

from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import re
import sys


def check(root):
    def lines(name):
        return (root / name).read_text().splitlines()

    modules = lines("checked/lean/Referee.modules")
    requested = [s for s in lines("checked/lean/Referee.txt") if s and not s.startswith("#")]
    assert [f"import {m}" for m in modules] == lines("MedJMComplete.lean")
    assert len(modules) == len(set(modules))
    print("Imported modules in the checked registry", len(modules))

    paths = set()
    for line in lines("sources.sha256"):
        digest, path = line.split("  ", 1)
        assert path not in paths and not Path(path).is_absolute() and ".." not in Path(path).parts
        assert sha256((root / "checked" / path).read_bytes()).hexdigest() == digest, path
        paths.add(path)
    print("Re-read retained inputs", len(paths))

    def parse(s):
        return frozenset(filter(None, s.strip("#[]").split(", ")))

    allowed = {"propext", "Quot.sound", "Classical.choice"}
    declarations = set()
    theorems = defaultdict(list)
    counts = Counter()
    observed = []
    data = lines("Dependencies.log")
    for line in data[:-1]:
        kind, module, name, entry = line.split("\t")
        if kind == "MODULE":
            observed.append(module)
            continue
        assert kind in {"CONSTRUCTOR", "DEFINITION", "THEOREM", "INDUCTIVE", "RECURSOR"}, line
        counts[kind] += 1
        declarations.add(name)
        assert parse(entry) <= allowed, (name, entry)
        if kind == "THEOREM":
            theorems[name].append(parse(entry))
    assert observed == modules
    assert data[-1].split("\t") == ["TOTAL", str(len(modules)), str(counts["THEOREM"]),
                                     str(sum(counts.values()))]
    print("Declaration entries", sum(counts.values()), "distinct names", len(declarations))
    print("Theorem entries", counts["THEOREM"], "distinct names", len(theorems))
    print("Total by kind", *sorted(counts.items()))
    print("Project axioms 0, dependencies outside three standard axioms 0")

    printed = []
    for line in lines("Statements.log"):
        m = re.fullmatch(r"'(.+)' (depends on axioms: (\[.*\])|does not depend on any axioms)", line)
        if not m:
            continue
        name = m[1]
        deps = parse(m[3] or "[]")
        assert name in theorems and all(d == deps for d in theorems[name]), name
        printed.append(name)
    assert printed == requested
    print("Named theorems whose #print axioms agrees with the declaration dump", len(printed))
    article = [s.split("\t")[-1].split()[0] for s in lines("checked/lean/Claims.tsv")[1:]]
    assert len(article) == len(set(article)) == 13
    assert [k for k in printed if k.startswith("HardPetal.Article.")] == article
    for name in article:
        print(name, ", ".join(sorted(theorems[name][0])))

    # Follow both proof bodies and statement types backwards from the
    # explicit hypothesis. Merge duplicate printed names conservatively.
    parents = defaultdict(set)
    seen = Counter()
    ext = "HardPetal.Trail.Connection"
    for line in lines("References.tsv"):
        module, name, ty, body = line.split("\t")
        seen[(module, name)] += 1
        for ref in (ty + " " + body).split():
            parents[ref].add(name)
    assert seen == Counter(tuple(l.split("\t")[1:3]) for l in data[:-1] if not l.startswith("MODULE\t"))
    assert ext in declarations
    touched, todo = {ext}, [ext]
    while todo:
        for parent in parents[todo.pop()] - touched:
            touched.add(parent)
            todo.append(parent)
    assert touched & set(article) == {"HardPetal.Article.theorem12"}
    print("Dependents of the explicit Connection input by project name, including types")
    for name in sorted(touched - {ext}):
        print("   ", name)
    print("Article entries with a route to that input", len(touched & set(article)))
    for suffix in ("Space.doubling_values", "Space.doubling_positive", "Trail.plus", "Trail.minus",
                   "Warp.CompactSphere.lemma32", "Petal.Fill.Outside.Drawing.unlabelled",
                   "Petal.Fill.Outside.prescribed", "Petal.Fill.Outside.arbitrary",
                   "Petal.Fill.Outside.spectrum", "Space.three_required"):
        name = "HardPetal." + suffix
        assert name in theorems and name not in touched, name
        print("No reference to Connection in project closure", name)

    # Kernel.Environment.replay omits unsafe and partial declarations.
    # Verify the entire edge boundary, not just the thirteen named entries.
    scope = lines("ReplayScope.log")
    excluded = set()
    excluded_rows = Counter()
    modes = Counter()
    kinds = {r[2]: r[0] for line in data[:-1] if (r := line.split("\t"))[0] != "MODULE"}
    for row in scope:
        if not row.startswith("EXCLUDED\t"):
            continue
        tag, module, name, unsafe, partial = row.split("\t")
        assert kinds[name] == "DEFINITION"
        assert (name.endswith("._unsafe_rec") and (unsafe, partial) == ("unsafe=false", "partial=true")
                or name.endswith(".ctorIdx._impl") and (unsafe, partial) == ("unsafe=true", "partial=false")), name
        excluded.add(name)
        excluded_rows[(module, name)] += 1
        modes[(unsafe, partial)] += 1
    assert "Alternative bodies 0" in scope
    assert f"Modules {len(modules)}, entries {sum(counts.values())}, distinct names {len(declarations)}" in scope
    assert (f"Excluded entries {sum(excluded_rows.values())}, distinct excluded names {len(excluded)}, "
            "excluded theorem entries 0") in scope
    for entry, count in excluded_rows.items():
        assert seen[entry] == count
    for name in excluded:
        regular = name.rsplit(".", 1)[0]
        assert kinds[regular] == "DEFINITION" and regular not in excluded, regular
        assert not parents[name] - excluded, (name, parents[name] - excluded)
    print("Replay filter", sorted(modes.items()))
    print("Eligible project names", len(declarations - excluded), "including all", len(theorems), "theorem names")
    print("Eligible project references to excluded auxiliary names 0, including types and values")

    previous = Counter(lines("checked/overnight_artifacts/lifecycle/logs/gate3/decls/declarations.tsv"))
    current = Counter(lines("legacy/declarations.tsv"))
    assert not previous - current and not (root / "legacy/native.tsv").read_bytes()
    print("Preserved historical records", sum(previous.values()), "in", sum(current.values()))
    print("Registry and statement cross-check passed.")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("Run python3 -I crosscheck.py PATH_TO_CHECKED_REPORT without -O")
    check(Path(sys.argv[1]))
