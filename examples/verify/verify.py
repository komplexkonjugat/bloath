"""Check the example proof closures from a checkout with the native drivers."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
MATH = ROOT / "native-math"
HERE = Path(__file__).resolve().parent
ALIASES = {"induction": "doubling", "search": "slice_search", "suffix": "slice_suffix"}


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

    return list(visit(module(path)))


def mathematical(driver, path, output="-"):
    roles = HERE / "roles" / (path.stem + ".roles")
    args = [driver, output, roles if roles.is_file() else "-"]
    for name, file in sources(path):
        args.extend([name, file])
    if subprocess.run(args).returncode:
        raise SystemExit(f"verification failed: {path}")


def locked(directory):
    def encode(data):
        return json.dumps(data, ensure_ascii=False, separators=(",", ":")).encode()

    raw = (directory / "oath.lock").read_bytes()
    lock = json.loads(raw)
    entries = lock["entries"]
    digest = hashlib.sha256(b"oath.lock.v1\n" + encode(entries)).hexdigest()
    if encode(lock) + b"\n" != raw or lock["version"] != 1 or lock["checksum"] != digest:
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
            or proof["path"] != entry["attachment"]):
        raise ValueError(f"{directory}: reference mismatch")
    return target, proof["text"]


def linked(args, path, output):
    directory = path.parent
    target, baseline = locked(directory)
    ref = directory / "reference.blood"
    if path.stem == "reference":
        if baseline != path.read_text():
            raise ValueError(f"{path}: attachment mismatch")
        goal = ["contract", target, ref]
    else:
        mode = "u64" if path.stem in ("varint_len", "ilog") else "typed"
        goal = [mode, target, ref, path.with_suffix(".blood")]
    prefix = output / path.stem
    for kind in ("oks", "okc"):
        with prefix.with_suffix("." + kind).open("wb") as stream:
            subprocess.run([args.native, kind, *goal, path], stdout=stream, check=True)
    oks = prefix.with_suffix(".oks")
    okc = prefix.with_suffix(".okc")
    subprocess.run([args.native, "replay", *goal, oks, okc], check=True)
    subprocess.run([args.replay, "--okc", okc], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--driver", type=Path, required=True)
    parser.add_argument("--native", type=Path, default="native")
    parser.add_argument("--replay", type=Path, default="oath-replay")
    parser.add_argument("--output", type=Path)
    parser.add_argument("paths", type=Path, nargs="*")
    args = parser.parse_args()
    files = args.paths or sorted(p for tree in ("examples", "release-examples")
                                 for p in (ROOT / tree).rglob("*.proof"))
    with tempfile.TemporaryDirectory() as temp:
        output = args.output or Path(temp)
        output.mkdir(exist_ok=True)
        for path in files:
            print(path, flush=True)
            if "ecosystem" in path.parts:
                linked(args, path.resolve(), output)
            else:
                mathematical(args.driver, path.resolve())


if __name__ == "__main__":
    main()
