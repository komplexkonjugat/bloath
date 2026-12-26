// Optional, specific to the three examples and the documented toolchain.
// Run after compare.mjs. A different disassembly shape fails the assertions.
// This reads local build products. It has no role in authorizing an edit.
import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {resolve} from "node:path";

assert(process.argv.length === 3, "usage: node release-examples/inspect.mjs COMPARISON_DIR");
const dir = resolve(process.argv[2]);
const run = (exe, args) => execFileSync(exe, args, {encoding: "utf8"});
const sha = path => createHash("sha256").update(readFileSync(path)).digest("hex");
const count = (text, re) => [...text.matchAll(re)].length;
const host = "x86_64-unknown-linux-gnu";
const web = "wasm32-unknown-unknown";

function llvm(file, flags, symbol, remaining) {
    const text = run(process.env.BLOOD_CC || "clang", ["-S", "-emit-llvm", ...flags, "-o", "-", file]);
    // Inspect the function body itself. The ABI wrapper can inline a copy.
    const body = text.match(/^define .*@"blood\$example_example\.[^"]+".*?\n[^]*?^}/m)?.[0];
    assert(body?.includes(`example.${symbol}$`));
    assert.equal(count(body, /call void @__blood_trap_bounds/g), remaining.length);
    if (symbol === "binary_search") {
        assert.equal(count(body, /icmp (?:samesign )?ugt i64 %arg_0_len, %/g), remaining.length);
        assert.match(body, /load i32,/);
    } else {
        assert.match(body, /icmp ult i32 %arg_0, 10000001/);
        assert.equal(count(body, /call void @__blood_trap_requires_violation/g), 1);
        assert.equal(count(body, /call void @__blood_trap_integer_overflow/g), 1);
        for (const [origin, slot] of [[29, 3], [70, 4]]) {
            const cmp = new RegExp(`icmp (?:samesign )?ugt i64 %slot_${slot}\\.[^,]+, 9999999`);
            assert.equal(cmp.test(body), remaining.includes(origin));
        }
    }
}

function native(file, symbol, remaining) {
    const text = run("objdump", ["-d", "--no-show-raw-insn", `--disassemble=${symbol}`, file]);
    assert(text.includes(`<${symbol}@@Base>:`));
    if (symbol === "binary_search") {
        assert.match(text, /cmp\s+%r\w+d,\(%r\w+,%rsi,4\)/);
        assert.match(text, /cmp\s+%eax,%edx\n\s+\w+:\s+jae/);
        assert.match(text, /cmp\s+%edx,%edi\n\s+\w+:\s+jne/);
        assert.equal(count(text, /cmp\s+%rsi,%r14\n\s+\w+:\s+jbe/g), remaining.length);
    } else {
        assert.match(text, /cmp\s+\$0x989680,%r14d\n\s+\w+:\s+ja\s/);
        assert.equal(count(text, /mov\s+\$0x98968,%edx\n\s+\w+:\s+call/g), remaining.length);
        for (const [origin, reg] of [[29, "rdi"], [70, "r10"]]) {
            const cmp = new RegExp(`cmp\\s+\\$0x989680,%${reg}\\n\\s+\\w+:\\s+jae`);
            assert.equal(cmp.test(text), remaining.includes(origin));
        }
    }
    // Include explicit NOPs in the symbol, exclude padding outside it.
    return count(text, /^\s*[\da-f]+:\s+\S+/gm);
}

function wasm(file, symbol, remaining) {
    const text = run("wasm2wat", [file]);
    const index = text.match(new RegExp(`\\(export "${symbol}" \\(func (\\d+)\\)\\)`))?.[1];
    assert(index);
    const body = text.split(`  (func (;${index};)`)[1].split("\n  (")[0];
    const dis = run("wasm-objdump", ["-d", file]);
    const code = dis.split(`func[${index}] <${symbol}>:`)[1].split(/\n[\da-f]+ func\[/)[0];
    const lines = code.split("\n").map(line => line.split("|")[1]?.trim())
        .filter(line => line && !line.startsWith("local["));
    assert.equal(lines.at(-1), "end");
    for (const s of [body, lines.join("\n")]) {
        if (symbol === "binary_search") {
            assert.match(s, /i32\.load\b/);
            assert.match(s, /i32\.ge_u\s+br_if/);
            assert.match(s, /i64\.ne\s+br_if/);
            assert.equal(count(s, /i32\.le_u\s+br_if/g), remaining.length);
        } else {
            assert.match(s, /i32\.const 10000000\s+i32\.gt_u\s+br_if/);
            assert.match(s, /i32\.const 542027868\s+i32\.const 0\s+call 9\s+unreachable/);
            assert.match(s, /i32\.const 542027868\s+i32\.const 48\s+call 7\s+unreachable/);
            assert.match(s, /i32\.ge_u\s+br_if/);
            assert.equal(count(s, /i64\.const 10000000\s+i64\.ge_u\s+br_if/g), remaining.length);
        }
        for (const origin of [19, 29, 70]) {
            const trap = new RegExp(`i32\\.const ${origin}\\s+call \\d+\\s+unreachable`);
            assert.equal(trap.test(s), remaining.includes(origin));
        }
    }
    // Include block, loop and end opcodes. Local declarations are separate.
    return lines.length;
}

function image(path, edit, before, after, a, b) {
    const original = `${path}/${before}.bir`, candidate = `${path}/${after}.bir`;
    assert.equal(sha(original), a);
    assert.equal(sha(candidate), b);
    const expected = readFileSync(original);
    assert.deepEqual(edit.spans.map(s => s.role), ["ownership", "bounds"]);
    for (const s of edit.spans) {
        assert.equal(s.end, s.start + 1);
        assert.equal(expected[s.start], 0);
        expected[s.start] = 1;
    }
    assert(expected.equals(readFileSync(candidate)));
}

for (const [site, origin] of [["0.3.6", 19], ["0.8.13", 29], ["0.15.17", 70]]) {
    const search = origin === 19;
    const symbol = search ? "binary_search" : "prime_count_efficient";
    for (const [ext, target] of [["so", host], ["wasm", web]]) {
        const path = `${dir}/${ext}-${site}`;
        const {verdict, optimization: o} = JSON.parse(readFileSync(`${path}.json`));
        const r = o.release;
        assert(verdict === "PROVED" && o.version === 1 && o.applied && r.correspondence && r.rechecked);
        assert(o.o1 === "validated" && o.stage === "complete" && r.stock_original === "accepted");
        assert(r.binary_changed && r.baseline.sha256 !== r.optimized.sha256);
        assert.equal(r.backend_check_survives, "unknown");
        assert.equal(r.target, target);
        assert.equal(r.symbol, symbol);
        assert.equal(r.edit.target, target);
        for (const {site: s, operation} of [o.edit, r.edit]) {
            assert.equal(`${s.frame}.${s.block}.${s.instruction}`, site);
            assert.equal(operation.origin, origin);
            assert.equal(operation.before, "LoadPlace.Checked");
            assert.equal(operation.after, "LoadPlace.Proved");
        }
        image(path, o.edit, "original", "candidate", o.original_sha256, o.candidate_sha256);
        image(path, r.edit, "release", "optimized", r.original_sha256, r.candidate_sha256);
        assert.equal(sha(`${dir}/${symbol}-${site}.${ext}`), r.baseline.sha256);
        const flags = ["-O3", "-flto=thin", ...(ext === "so" ? ["-march=x86-64-v3"] :
            ["-msimd128", "-mbulk-memory", "-mmutable-globals", "-msign-ext", "-mnontrapping-fptoint"]),
            "-ffp-contract=off", "-Wno-override-module", "-ffunction-sections", "-fdata-sections",
            ...(ext === "so" ? ["-faddrsig"] : []), "-Werror=frame-larger-than",
            ...(ext === "so" ? ["-fPIC"] : []), `--target=${target}`];
        assert.deepEqual(r.flags, flags);
        const counts = ["baseline", "optimized"].map(label => {
            const ir = `${path}/${label}.ll`;
            const binary = `${path}/${label}.${ext}`;
            assert.equal(sha(ir), r[label].shard_sha256);
            assert.equal(sha(binary), r[label].sha256);
            const remaining = (search ? [19] : [29, 70]).filter(i => label === "baseline" || i !== origin);
            llvm(ir, flags, symbol, remaining);
            return (ext === "so" ? native : wasm)(binary, symbol, remaining);
        });
        console.log(JSON.stringify({site, symbol, target, origin, binding: r.binding, counts,
            delta: counts[1] - counts[0], backend_check_survives: false,
            baseline: r.baseline.sha256, optimized: r.optimized.sha256}));
    }
}
