"""Check all proof closures, locked references and linked ecosystem pairs.

In a prepared Blood workspace, copy examples/verify there and add
"examples/verify" to the staged workspace.blood members. From that stage:

    blood build example_checks.main -o "$BIN/check-examples"
    blood build oath.native.main -o "$BIN/native"
    blood build oath.main -o "$BIN/bloath"
    BLOOD_STD_STORE="$BIN/native-store" "$BIN/native" build --std-store "$BIN/native-store"
    BLOOD_STD_STORE="$BIN/std-store-oath" "$BIN/bloath" build --std-store "$BIN/std-store-oath"

Run from the checkout with the matching oath-replay on PATH and with BLOOD_STD_STORE
unset or pointing at the store for bloath:

    python3 examples/verify/verify.py --driver "$BIN/check-examples" \\
        --pin "$BIN/bloath" --native "$BIN/native" --native-store "$BIN/native-store"

Pass individual proof paths for focused checks. --output DIR also keeps
certificates, statements and per-declaration charges for mathematical proofs.
Their subjects are source fragments. The .roles files supply mathematical
statements in the imported namespace. Only the native driver links Blood.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[2]
MATH = ROOT / "native-math"
HERE = Path(__file__).resolve().parent
ECOSYSTEM = ROOT / "release-examples" / "ecosystem"
ALIASES = {"induction": "doubling", "search": "slice_search", "suffix": "slice_suffix"}
SHOWCASES = {"varint_len", "ilog", "frame_samples", "value_size", "slots_of"}


def inventory(files):
    """Keep the original obligations even if an entire file disappears."""
    for roles, names in {
        "entry live": """
            examples/countdown examples/recede examples/remaining examples/restricted
            examples/oaths/bisect examples/oaths/double examples/oaths/repeated examples/oaths/split
            examples/primes/packed examples/primes/sieve examples/primes/trial
            examples/slices/count_lt examples/slices/count_lt_short examples/slices/first_diff
            examples/slices/first_diff_short examples/slices/lower_short examples/slices/midpoint_alt
            release-examples/border/frame""",
        "entry live swap": "examples/slices/lower examples/slices/upper",
        "entry": """
            examples/primes/demo.packed examples/primes/direct.guarded examples/primes/direct.trial
            examples/primes/guarded_packed examples/slices/total release-examples/border/edges
            release-examples/border/tiles.frame release-examples/prime/prime_count_efficient
            release-examples/prime_count_reference release-examples/search/binary_search
            release-examples/ecosystem/varint_len/reference""",
        "domain": "examples/slices/adjacent examples/slices/bounds",
        "domain expected": """
            examples/oaths/five examples/primes/nine examples/primes/six examples/slices/count_lt_bug
            examples/slices/first_diff_bug examples/slices/tie""",
    }.items():
        for name in names.split():
            path = ROOT / (name + ".proof")
            found = re.findall(r"^(?:attach|lemma)\s+(\w+)", path.read_text(), re.M)
            if [r for r in found if r in roles.split()] != roles.split():
                raise ValueError(f"{path}: expected {roles}")
    roles = {p.stem for p in (HERE / "roles").glob("*.roles")}
    attached = {p.stem for p in files if p.parent.parent != ECOSYSTEM
                and re.search(r"^attach\s", p.read_text(), re.M)}
    if roles != attached:
        raise ValueError(f"role inventory mismatch: {sorted(roles ^ attached)}")
    targets = {p.parent.name for p in files if p.parent.parent == ECOSYSTEM and p.stem == p.parent.name}
    if targets != SHOWCASES:
        raise ValueError(f"wrong ecosystem inventory: {sorted(targets)}")


def module(path):
    return ALIASES.get(path.stem, path.stem)


def sources(path):
    # The native loader has a flat namespace. Use local copies first and
    # resolve common imports from the same libraries as the package tests.
    pool = {p.stem: p for p in MATH.glob("*.proof")}
    if path.parent.name == "border":
        pool.update({n: MATH / "oaths" / f"{n}.proof" for n in ("spec", "bounds")})
    if path.parent.name == "search":
        pool.update({module(p): p for p in (MATH / "slices").glob("*.proof")})
    pool.update({module(p): p for p in path.parent.glob("*.proof")})
    seen = set()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        p = pool[name]
        for dep in re.findall(r"^import\s+(\w+)", p.read_text(), re.M):
            yield from visit(dep)
        yield name, p

    result = list(visit(module(path)))
    if result[-1][1] != path:
        raise ValueError(f"{path}: ambiguous module name")
    return result


def mathematical(args, path, prefix):
    roles = HERE / "roles" / (path.stem + ".roles")
    cmd = [args.driver, prefix, roles if roles.is_file() else "-"]
    for name, file in sources(path):
        cmd.extend([name, file])
    receipt = subprocess.run(cmd, check=True, stdout=subprocess.PIPE, text=True)
    print(receipt.stdout, end="", flush=True)
    charge = re.search(r"(\d+) ticks\s*$", receipt.stdout)
    if not charge:
        raise ValueError(f"{path}: missing kernel charge")
    ticks = int(charge[1])
    for kind in (".okp", ".okc"):
        replay_fuel(args.replay, str(prefix) + ".oks", Path(str(prefix) + kind), ticks)
    subprocess.run([args.replay, "--okc", str(prefix) + ".okc"], check=True)


def locked(directory, pin_driver):
    def encode(data):
        return json.dumps(data, ensure_ascii=False, separators=(",", ":")).encode()

    raw = (directory / "oath.lock").read_bytes()
    lock = json.loads(raw)
    entries = lock["entries"]
    digest = hashlib.sha256(b"oath.lock.v1\n" + encode(entries)).hexdigest()
    if (encode(lock) + b"\n" != raw or lock["version"] != 1 or lock["checksum"] != digest
            or list(lock) != ["version", "entries", "checksum"]):
        raise ValueError(f"{directory}: invalid lock")
    entry, = entries
    snapshot, = entry["baseline"]
    proof, = entry["proofs"]
    pin = entry["signature"]
    name = directory.name
    target = "example." + ("pb_varint_len" if name == "varint_len" else name)
    high = {"frame_samples": 255, "slots_of": 3458764513820540928}.get(name, 2**64 - 1)
    if (entry["function"] != target or pin["target"] != target or pin["mode"] != "reference"
            or pin["domain"] != {"lo": 0, "hi": high} or pin["claim"] != pin["oath_hash"]
            or entry["source"] != "reference.blood" or snapshot["path"] != entry["source"]
            or snapshot["text"] != (directory / entry["source"]).read_text()
            or proof["path"] != entry["attachment"] or not entry["standalone"]
            or proof["path"] != ("ilog.proof" if name == "ilog" else "reference.proof")):
        raise ValueError(f"{directory}: reference mismatch")
    # Recompile the marked source, execute the admission witness and recover
    # every field, including the linked BIR digest and the oath hash. This
    # also exercises the consumer's canonical lock reader without repinning.
    cmd = [pin_driver, "pin", directory / "reference.blood", target, "--hash-only", "--json"]
    fresh = subprocess.run(cmd, check=True, stdout=subprocess.PIPE)
    if json.loads(fresh.stdout) != pin:
        raise ValueError(f"{directory}: regenerated signature differs from the pin")
    return target, proof["text"]


def replay_fuel(driver, statements, evidence, ticks):
    """Replay the same statements at the exact charge and one tick short."""
    kind = evidence.suffix[1:] + "1"
    cmd = [driver, "--native-" + kind, statements, evidence, "--fuel"]
    exact = subprocess.run([*cmd, str(ticks)], check=True, stdout=subprocess.PIPE, text=True)
    if "residual 0" not in exact.stdout:
        raise ValueError(f"{evidence}: missing closed replay receipt")
    short = subprocess.run([*cmd, str(ticks - 1)], capture_output=True, text=True)
    if short.returncode != 1 or "REJECTED (native replay)" not in short.stderr:
        raise ValueError(f"{evidence}: expected rejection at {ticks - 1} ticks")
    print(f"{kind.upper()} {ticks} ticks, residual 0; rejected {ticks - 1}", flush=True)


def linked(args, goal, path, prefix):
    env = os.environ.copy()
    if args.native_store:
        env["BLOOD_STD_STORE"] = str(args.native_store)
    report = subprocess.run([args.native, "check", *goal, path], env=env, stdout=subprocess.PIPE)
    if report.returncode:
        if report.stdout:
            for target in json.loads(report.stdout)["targets"]:
                for g in target["goals"]:
                    result = g["result"]
                    if result["status"] != "proved" and not g["blocked"]:
                        print(f'{g["id"]}: {result["code"]} {result["detail"]}', file=sys.stderr)
        report.check_returncode()
    target, = json.loads(report.stdout)["targets"]
    job, = (j for j in target["jobs"] if j["role"] == "target")
    ticks = job["total"]["ticks"]
    if (ticks <= 0 or target["residual"] or target["verdict"] != "PROVED" or not target["roots"]
            or target["goals_proved"] != target["goals_total"]):
        raise ValueError(f"{path}: incomplete target")
    oks = prefix.with_suffix(".oks")
    for kind in ("oks", "okp", "okc"):
        file = prefix.with_suffix("." + kind)
        data = subprocess.run([args.native, kind, *goal, path], env=env, stdout=subprocess.PIPE, check=True)
        header = {"oks": b"OKS\x01N\x01", "okp": b"OKP1", "okc": b"OKC1\x01"}
        if not data.stdout.startswith(header[kind]):
            raise ValueError(f"{path}: incorrect {kind} framing")
        if kind == "okc":
            if data.stdout[13:21] != bytes(8):
                raise ValueError(f"{path}: nonzero grant mask")
        else:
            expected = target["plan"] if kind == "oks" else job["certificate"]
            if hashlib.sha256(data.stdout).hexdigest() != expected:
                raise ValueError(f"{path}: {kind} differs from Check")
        file.write_bytes(data.stdout)
        if kind != "oks":
            subprocess.run([args.native, "replay", *goal, oks, file], env=env, check=True)
            replay_fuel(args.replay, oks, file, ticks)
    subprocess.run([args.replay, "--okc", prefix.with_suffix(".okc")], check=True)


def checks(files):
    references = set()
    for path in files:
        if path.parent.parent != ECOSYSTEM:
            yield path
            continue
        directory = path.parent
        if directory not in references:
            references.add(directory)
            yield directory / "oath.lock"
        if path.stem != "reference":
            yield path


def check(args, path, output, temp):
    prefix = (output / path.relative_to(ROOT)).with_suffix("")
    prefix.parent.mkdir(parents=True, exist_ok=True)
    directory = path.parent
    if directory.parent != ECOSYSTEM:
        mathematical(args, path, prefix)
        return
    name = directory.name
    target, baseline = locked(directory, args.pin)
    ref = directory / "reference.blood"
    if path.name == "oath.lock":
        sibling = directory / "reference.proof"
        if sibling.exists() or name == "varint_len":
            if sibling.read_text() != baseline:
                raise ValueError("reference attachment mismatch")
        script = temp / (name + "-reference.proof")
        script.write_text(baseline)
        linked(args, ["contract", target, ref], script, prefix.parent / "reference")
        return
    if path.stem != name:
        raise ValueError("unknown linked proof")
    mode = "u64" if name in ("varint_len", "ilog") else "typed"
    linked(args, [mode, target, ref, path.with_suffix(".blood")], path, prefix)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--driver", type=Path, required=True)
    parser.add_argument("--native", type=Path, default="native")
    parser.add_argument("--native-store", type=Path)
    parser.add_argument("--pin", type=Path, default="bloath")
    parser.add_argument("--replay", type=Path, default="oath-replay")
    parser.add_argument("--output", type=Path)
    parser.add_argument("paths", type=Path, nargs="*")
    args = parser.parse_args()
    files = [p.resolve() for p in args.paths] or sorted(
        p for tree in ("examples", "release-examples") for p in (ROOT / tree).rglob("*.proof"))
    if not args.paths:
        inventory(files)
    for path in files:
        if path.suffix != ".proof" or not path.is_file() or not path.is_relative_to(ROOT):
            parser.error(f"expected a proof file in the checkout: {path}")
    failed = []
    checked = 0
    with tempfile.TemporaryDirectory() as temp:
        output = args.output or Path(temp)
        for path in checks(files):
            label = path.relative_to(ROOT)
            print(label, flush=True)
            checked += 1
            try:
                check(args, path, output, Path(temp))
            except (subprocess.CalledProcessError, KeyError, ValueError, OSError) as exc:
                print(f"{label}: {exc}", file=sys.stderr)
                failed.append(str(label))
    print(f"{checked-len(failed)}/{checked} checks passed for {len(files)} proof files")
    if failed:
        raise SystemExit("Failed: " + ", ".join(failed))


if __name__ == "__main__":
    main()
