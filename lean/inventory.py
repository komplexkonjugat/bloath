"""Check the pinned leanexport DAG independently of nanoda's pretty printer.

Each row pins a group (C: constructive, A: additional aggregate, F: optional
artifact), name, normalized type, transitive dependency fingerprint and exact
axiom set. The consumer reviews the TSV separately. Binder annotations
and export-local indices disappear; de Bruijn indices, expression kinds,
universe parameters and their order remain. Proof terms contribute their references;
definitions also contribute their bodies. Treat a mutual inductive block as
one dependency including its constructors and reduction rules.
"""

import hashlib
import json
import os
import re
import subprocess
import sys
from graphlib import TopologicalSorter
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(*values):
    return hashlib.sha256(json.dumps(values, separators=(",", ":"), sort_keys=True).encode()).hexdigest()


# Lean embeds the defining module in two hygienic helper names generated
# by `deriving DecidableEq` for Ty. Keep the pre-move fingerprint spelling
# only for these exact helpers. Check every body and dependency as usual;
# reject the obsolete spelling in the input so the map stays injective.
TY_HELPERS = {
    ("Oath", "BIR", "Ty", "match_on_same_ctor", *kind, "_@", "Oath", "BIR", "Types",
     324402063, "_hygCtx", "_hyg", 26):
    ("Oath", "BIR", "Ty", "match_on_same_ctor", *kind, "_@", "Oath", "BIR", "Machine",
     324402063, "_hygCtx", "_hyg", 26)
    for kind in ((), ("het",))
}


def unique(names, label):
    require(names and len(set(names)) == len(names), f"empty or duplicate {label}")
    return set(names)


def parity(expected, actual, label):
    diff = expected ^ unique(actual, label)
    require(not diff, f"{label} mismatch: {sorted(diff)[:5]}")


def replay_labels(directory):
    # Only the subject labels vary with the build image. Bind each literal
    # to its file and role in the re-read frames, including both comparisons.
    output = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "ReplayLabels.lean", directory],
        text=True)
    labels = {}
    for line in output.splitlines():
        slot, label = line.split()
        role = slot.split(".")[1]
        pattern = r"equiv_[A-Z2-7]{52}" if role == "equiv" else role + r"_[0-9a-f]{32}"
        require(re.fullmatch(pattern, label) and label not in labels, f"invalid label at {slot}")
        labels[label] = slot
    require(len(set(labels.values())) == 22, "incomplete replay labels")
    return labels


class Export:
    def __init__(self, labels=None):
        self.labels = labels or {}
        self.names = [()]
        self.levels = [digest("zero")]
        self.expr = []
        self.edges = []
        self.decls = {}
        self.groups = {}
        self.types = {}
        self.headers = {}
        self.axioms = set()

    def expression(self, tag, data):
        children = ()
        ref = None
        if tag == "const":
            ref = data["name"]
            payload = self.names[ref], [self.levels[u] for u in data["us"]]
        elif tag == "sort":
            payload = self.levels[data]
        elif tag == "strVal" and data in self.labels:
            payload = ("replay label", self.labels[data])
        elif tag in ("bvar", "natVal", "strVal"):
            payload = data
        elif tag == "proj":
            ref = data["typeName"]
            payload = self.names[ref], data["idx"]
            children = (data["struct"],)
        elif tag == "app":
            children = data["fn"], data["arg"]
            payload = None
        elif tag in ("forallE", "lam"):
            # leanexport shares alpha-equivalent nodes. Binder names and
            # implicitness can come from a different use in the other group.
            children = data["type"], data["body"]
            payload = None
        elif tag == "letE":
            children = data["type"], data["value"], data["body"]
            payload = None
        else:
            raise ValueError(f"unknown expression {tag}")
        self.edges.append((ref, children))
        self.expr.append(digest(tag, payload, *[self.expr[i] for i in children]))

    def declaration(self, tag, data):
        block = data if tag == "inductive" else {tag: [data]}
        members, body, todo = [], [], []
        for kind, rows in block.items():
            for row in rows:
                name = self.names[row["name"]]
                members.append(name)
                item = dict(row)
                for key in ("name", "induct"):
                    if key in item:
                        item[key] = self.names[item[key]]
                for key in ("levelParams", "all", "ctors"):
                    if key in item:
                        item[key] = [self.names[i] for i in item[key]]
                for key in ("type", "value"):
                    if key in item:
                        todo.append(item[key])
                        item[key] = self.expr[item[key]]
                if "rules" in item:
                    todo.extend(r["rhs"] for r in item["rules"])
                    item["rules"] = [(self.names[r["ctor"]], r["nfields"], self.expr[r["rhs"]])
                                     for r in row["rules"]]
                if kind == "axiom":
                    self.axioms.add(name)
                if kind == "thm":
                    self.types[name] = digest(item["levelParams"], item["type"])
                    params = ",".join(".".join(map(str, u)) for u in item["levelParams"])
                    self.headers[name] = ".{" + params + "}" if params else ""
                    del item["value"]
                body.append((kind, item))
        deps, seen = set(), set()
        while todo:
            i = todo.pop()
            if i in seen:
                continue
            seen.add(i)
            ref, children = self.edges[i]
            if ref is not None:
                deps.add(self.names[ref])
            todo.extend(children)
        for name in members:
            require(name not in self.groups, f"duplicate declaration {name}")
            self.groups[name] = members[0]
        self.decls[members[0]] = digest(body), deps.difference(members)

    def read(self, stream):
        meta = json.loads(next(stream))["meta"]
        require(meta == {"exporter": {"name": "lean4export", "version": "3.1.0"},
                         "format": {"version": "3.1.0"},
                         "lean": {"version": "4.37.1", "githash": "6be762c4573d467cf3159beda61a8e74cc269a36"}},
                "wrong Lean or exporter")
        for line in stream:
            d = json.loads(line)
            if "in" in d:
                require(d.pop("in") == len(self.names), "bad name index")
                (tag, v), = d.items()
                name = self.names[v["pre"]] + (v["str" if tag == "str" else "i"],)
                require(name not in TY_HELPERS.values(), "obsolete Ty helper name")
                self.names.append(TY_HELPERS.get(name, name))
            elif "il" in d:
                require(d.pop("il") == len(self.levels), "bad level index")
                (tag, v), = d.items()
                if tag == "param":
                    value = self.names[v]
                elif tag == "succ":
                    value = self.levels[v]
                else:
                    require(tag in ("imax", "max"), "bad universe")
                    value = [self.levels[i] for i in v]
                self.levels.append(digest(tag, value))
            elif "ie" in d:
                require(d.pop("ie") == len(self.expr), "bad expression index")
                (tag, v), = d.items()
                self.expression(tag, v)
            else:
                (tag, v), = d.items()
                require(tag in ("axiom", "quot", "inductive", "thm", "def", "opaque"), tag)
                self.declaration(tag, v)

    def inventory(self, names):
        roots = {tuple(n.split(".")): n for n in names}
        parity(set(roots), [n for n in self.types if n in roots], "exported theorem roots")
        # Dependencies can themselves be selected roots. Reject any unrelated
        # declaration without counting a requested dependency twice.
        graph = {g: {self.groups[d] for d in deps} for g, (_, deps) in self.decls.items()}
        # leanexport includes quotient and string literal support even
        # when only the kernel extensions refer to these declarations.
        used = set(roots) | {("Quot", "ind"), ("Char", "ofNat"), ("String", "ofList")}
        require(used <= set(graph), "missing kernel extension dependencies")
        closure, axioms = {}, {}
        order = list(TopologicalSorter(graph).static_order())
        for g in reversed(order):
            if g in used:
                used.update(graph[g])
        extra = set(graph) - used
        require(not extra, f"unrequested declarations in export: {list(extra)[:8]}")
        for g in order:
            body, refs = self.decls[g]
            closure[g] = digest(body, sorted(digest(d, closure[self.groups[d]]) for d in refs))
            axioms[g] = {".".join(g)} if g in self.axioms else set()
            for d in graph[g]:
                axioms[g].update(axioms[d])
        return {name: (self.types[g], closure[g], ",".join(sorted(axioms[g])) or "-")
                for g, name in roots.items()}


def compare(expected, actual):
    for name, fields in expected.items():
        require(actual[name] == fields, f"statement or dependency changed: {name}: {actual[name]}")


def controls(expected):
    name = next(iter(expected))
    _, deps, axioms = expected[name]
    try:
        parity(set(expected), [*expected, name], "configured roots")
    except ValueError:
        pass
    else:
        raise ValueError("duplicate root accepted")
    try:
        compare({name: expected[name]}, {name: (digest("True"), deps, axioms)})
    except ValueError:
        pass
    else:
        raise ValueError("changed statement accepted")


def check(mode, config, path, bin_dir):
    for tool, pin in [
        ("leanexport", "4f5226680a15811444273975284fcb78cf7f8e6af7afa6312ab41a5b945b8542"),
        ("nanoda_bin", "5c34d6124b19dfd23c7d0377b520893cf8adec5c23fa0c809dde9e38eb201ffe"),
    ]:
        require(hashlib.sha256((Path(bin_dir) / tool).read_bytes()).hexdigest() == pin, tool)
    # These units are compiled directly, outside Lake's content-addressed build.
    units = ["Refusal"]
    if mode == "full":
        units += ["Replay", "ChunkReplay", "LinkReplay", "MachineReplay", "KernelReplay",
                  "ScalarReplay", "LoopReplay", "LoopSemantics", "FaultReplay", "CallContract",
                  "CallReplay", "PairReplay", "CallSemantics", "CallFaults", "ViewPrefix",
                  "ViewTrace", "ViewAccess", "ViewReplay", "WordReplay"]
    for unit in units:
        obj = Path(".lake/build/lib/lean") / (unit + ".olean")
        require(obj.stat().st_mtime_ns >= Path(unit + ".lean").stat().st_mtime_ns, f"stale {unit}")
    rows = [line.split() for line in Path("theorems.tsv").read_text().splitlines()]
    unique([r[1] for r in rows], "expected roots")
    require(all(r[0] in ("C", "A", "F") for r in rows), "unknown root group")
    groups = {"constructive": "C", "aggregate": "CA", "full": "CAF"}[mode]
    expected = {name: tuple(fields) for group, name, *fields in rows if group in groups}
    controls(expected)
    names = json.loads(Path(config).read_text())["pp_declars"]
    parity(set(expected), names, "configured roots")
    export = Export(replay_labels(os.environ["OATH_PROOFS"]) if mode == "full" else None)
    with open(path) as stream:
        export.read(stream)
    actual = export.inventory(names)
    compare(expected, actual)
    for name in names:
        print(name + export.headers[tuple(name.split("."))])


if __name__ == "__main__":
    check(*sys.argv[1:])
