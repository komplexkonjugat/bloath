// Execute the actual cdylibs from three independent single-site transactions.
// Run from the repository root after building the distribution. No npm packages.
import assert from "node:assert/strict";
import {execFileSync, spawnSync} from "node:child_process";
import {createHash} from "node:crypto";
import {mkdirSync, readFileSync, writeFileSync} from "node:fs";
import {resolve} from "node:path";

const [out, mode = "--check"] = process.argv.slice(2);
assert(out && process.argv.length <= 4 && ["--bench", "--check"].includes(mode),
       "usage: node release-examples/compare.mjs NEW_DIR [--bench]");
const dir = resolve(out);
mkdirSync(dir, {mode: 0o700});
const run = (exe, args, opts) => execFileSync(exe, args, {encoding: "utf8", ...opts});
const bytes = file => readFileSync(file);
const digest = file => createHash("sha256").update(bytes(file)).digest("hex");
const pin = "b0b5db63e2bebbeeb3b480382934a978a3cc8b3446a3a56f02faf113b1ac1e36";
const cli = resolve("build/bin/blood-oath");
const examples = "release-examples";
assert.equal(run(cli, ["pin", "prime_count_reference.blood", "--hash-only"], {cwd: examples}), pin + "\n");
const native = `${dir}/native`;
run(process.env.BLOOD_CC || "clang", ["-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
    "release-examples/native.c", "-ldl", "-o", native]);

function build(symbol, site, ext) {
    const search = symbol === "binary_search";
    const pkg = search ? "search" : "prime";
    const target = ext === "so" ? "x86_64-unknown-linux-gnu" : "wasm32-unknown-unknown";
    const stock = `${dir}/${symbol}-${site}.${ext}`;
    // Stock Blood has no @oath marker. Preserve every source location,
    // including the line numbers used for caller blame and trap sites.
    const copy = `${dir}/stock-${ext}-${site}`;
    mkdirSync(copy);
    const file = search ? "export.blood" : "prime_count_efficient.blood";
    const text = bytes(`${examples}/${pkg}/${file}`).toString("utf8");
    assert.equal(text.match(/^@oath$/gm)?.length, 1);
    writeFileSync(`${copy}/package.blood`, bytes(`${examples}/${pkg}/package.blood`));
    writeFileSync(`${copy}/${file}`, text.replace(/^@oath$/m, "     "));
    run("blood", ["build", ".", "--emit", "cdylib", "--opt", "3", "--target", target, "-o", stock],
        {cwd: copy});
    const src = search ? [] : ["--oath", "prime_count_reference.blood", "--expect-oath", pin];
    const dest = `${dir}/${ext}-${site}`;
    const json = run(cli, ["prove", pkg, ...src, "--opt-site", site, "--opt-out", dest,
        ...(ext === "so" ? [] : ["--target", target]), "--json"], {cwd: examples});
    writeFileSync(`${dest}.json`, json);
    const {verdict, optimization: o} = JSON.parse(json);
    assert(verdict === "PROVED" && o.o1 === "validated" && o.applied && o.stage === "complete", json);
    const r = o.release;
    assert(r.rechecked && r.correspondence && r.symbol === symbol && r.target === target);
    if (!search) assert.equal(o.scope.coverage, "matching entry requires");
    assert.equal(r.stock_original, "accepted");
    assert.equal(r.stock_candidate, "refused selected proof annotation");
    const optimized = `${dest}/optimized.${ext}`;
    assert(bytes(stock).equals(bytes(`${dest}/baseline.${ext}`)));
    assert.equal(digest(stock), r.baseline.sha256);
    assert.equal(digest(optimized), r.optimized.sha256);
    assert.notEqual(r.baseline.sha256, r.optimized.sha256);
    return [stock, optimized];
}

const max = 0xffffffff, length = 65536, queries = 262144, sieves = 3;
const limit = 10000000, denied = [limit + 1, 0x80000000, max];
function* searches() {
    // Exhaust short ordered and unordered arrays, including duplicates.
    function* probe(xs, key) {
        let lo = 0, hi = xs.length;
        while (lo < hi) {
            const mid = Math.floor((lo + hi) / 2);
            if (xs[mid] < key) lo = mid + 1;
            else hi = mid;
        }
        if (xs.every((x, i) => !i || xs[i - 1] <= x))
            assert.equal(lo, xs.filter(x => x < key).length);
        yield [key, lo, xs];
    }
    for (let n = 0; n <= 8; n++) for (let i = 0; i < 3 ** n; i++) {
        const xs = Array.from({length: n}, (_, j) => [0, 1, max][Math.floor(i / 3 ** j) % 3]);
        for (const key of [0, 1, 2, max]) yield* probe(xs, key);
    }
    let seed = 0xc0ffee;
    const next = () => seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
    for (let i = 0; i < 1024; i++) {
        const xs = Array.from({length: i % 256 + 1}, next);
        if (i & 1) xs.sort((a, b) => a - b);
        yield* probe(xs, next());
    }
    for (const n of [4095, 4096, length]) {
        const xs = Array.from({length: n}, (_, i) => i >> 1);
        for (const key of [0, n >> 2, n >> 1, max]) yield* probe(xs, key);
    }
}

function primes() {
    // Independent full-byte sieve, including even numbers.
    const composite = new Uint8Array(limit + 1);
    for (let i = 2; i * i <= limit; i++) if (!composite[i])
        for (let j = i * i; j <= limit; j += i) composite[j] = 1;
    const ns = Array.from({length: 256}, (_, n) => n);
    for (const p of [17, 31, 127, 257, 997, 3161]) ns.push(p*p-1, p*p, p*p+1);
    ns.push(1000000, limit-1, limit, 9, limit, 0);
    const counts = new Map();
    let count = 0, i = 2;
    for (const n of ns.slice().sort((a, b) => a - b)) {
        while (i <= n) count += 1 - composite[i++];
        counts.set(n, count);
    }
    assert.equal(counts.get(limit), 664579);
    return ns.map(n => [n, counts.get(n), []]);
}

function wasm(file, search, cases) {
    const mod = new WebAssembly.Module(bytes(file));
    assert.equal(WebAssembly.Module.imports(mod).length, 0);
    // An unreachable instruction can leave the WASM stack pointer lowered.
    // Inspect the caller's trap record, then discard that instance.
    if (!search) for (const n of denied) {
        const x = new WebAssembly.Instance(mod).exports;
        x.__wasm_call_ctors();
        assert.throws(() => x.prime_count_efficient(n), WebAssembly.RuntimeError);
        const record = new DataView(x.memory.buffer, x.__blood_last_trap_ptr(), 24);
        assert.deepEqual(Array.from({length: 6}, (_, i) => record.getUint32(i * 4, true)),
                         [5, 0, 542027868, 0, 0, 0]);
    }
    const e = new WebAssembly.Instance(mod).exports;
    e.__wasm_call_ctors();
    const p = search ? e.blood_alloc(length * 4, 16) >>> 0 : 0;
    assert(!search || (p && p % 16 === 0));
    const trap = () => new DataView(e.memory.buffer).getUint32(e.__blood_last_trap_ptr(), true);
    const at = n => new Uint32Array(e.memory.buffer, p, n);
    for (const [k, expected, xs] of cases) {
        if (search) at(xs.length).set(xs);
        const result = search ? e.binary_search(p, xs.length, k) >>> 0 : Number(e.prime_count_efficient(k));
        assert.equal(result, expected, `${file}: n/key ${k}, length ${xs.length}`);
        assert.equal(trap(), 0);
        if (search) assert(at(xs.length).every((x, i) => x === xs[i]));
    }
    if (search) at(length).set(Uint32Array.from({length}, (_, i) => i));
    let expected = 0;
    for (let i = 0; i < queries; i++) expected += Math.imul(i, 2654435761) >>> 16;
    return {
        batch() {
            let sum = 0;
            const start = process.hrtime.bigint();
            if (search) {
                for (let i = 0; i < queries; i++)
                    sum += e.binary_search(p, length, Math.imul(i, 2654435761) >>> 16);
            } else {
                for (let i = 0; i < sieves; i++) sum += Number(e.prime_count_efficient(10000000));
            }
            const ns = Number(process.hrtime.bigint() - start);
            assert.equal(sum, search ? expected : sieves * 664579);
            assert.equal(trap(), 0);
            return ns;
        },
        close() { if (search) e.blood_free(p, length * 4); }
    };
}

function measure(symbol, site, cases) {
    const search = symbol === "binary_search";
    const names = build(symbol, site, "so");
    const web = build(symbol, site, "wasm");
    if (!search) for (const n of denied) {
        const out = spawnSync(native, [symbol, ...names, "--denied"], {input: `${n} 0 0\n`, encoding: "utf8"});
        assert.equal(out.status, 0, out.stderr);
        assert.equal(out.stdout, "1\n");
        const blame = out.stderr.trim().split("\n");
        assert.equal(blame.length, 2);
        assert.equal(blame[0], blame[1]);
        assert.equal(blame[0], "blood blame: caller example:example.prime_count_efficient (expr -1)");
    }
    const input = cases.map(([k, expected, xs]) => `${k} ${expected} ${xs.length} ${xs.join(" ")}\n`).join("");
    const rows = run(native, [symbol, ...names, mode], {input}).trim().split("\n");
    assert.equal(Number(rows.shift()), cases.length);
    const so = rows.map(row => row.split(" ").map(Number));
    const pair = web.map(file => wasm(file, search, cases));
    const samples = [];
    if (mode === "--bench") {
        assert.equal(so.length, 20);
        for (let round = 0; round < 24; round++) {
            const ns = [];
            for (const i of [round % 2, 1 - round % 2]) ns[i] = pair[i].batch();
            if (round >= 4) samples.push(ns);
        }
    }
    pair.forEach(w => w.close());
    const result = {symbol, site, cases: cases.length, denied: search ? [] : denied, batch: search ? queries : sieves,
                    native_ns: so, wasm_ns: samples};
    writeFileSync(`${dir}/${site}.json`, JSON.stringify(result) + "\n");
    console.log(JSON.stringify(result));
}

measure("binary_search", "0.3.6", [...searches()]);
const cases = primes();
for (const site of ["0.8.13", "0.15.17"]) measure("prime_count_efficient", site, cases);
