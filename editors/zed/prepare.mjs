// Zed builds its grammar from a Git revision containing src/parser.c.
// Keep both the generated parser and the machine-specific URL local.
import { execFileSync } from 'node:child_process';
import { cpSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const source = fileURLToPath(new URL('.', import.meta.url));
const grammar = resolve(source, '../tree-sitter');
const parser = resolve(source, 'build/parser');
const extension = resolve(source, 'build/bloath-proof');
execFileSync('tree-sitter', ['generate'], { cwd: grammar, stdio: 'inherit' });
mkdirSync(parser, { recursive: true });
cpSync(resolve(grammar, 'src'), resolve(parser, 'src'), { recursive: true });

function git(...args) {
  return execFileSync('git', args, { cwd: parser, encoding: 'utf8' }).trim();
}
git('init', '-q');
git('add', 'src');
if (git('diff', '--cached', '--name-only')) {
  git('-c', 'user.name=Bloath', '-c', 'user.email=bloath@localhost',
    '-c', 'commit.gpgsign=false', 'commit', '-qm', 'Generate the Bloath parser for Zed');
}

cpSync(resolve(source, 'languages'), resolve(extension, 'languages'), { recursive: true });
const manifest = readFileSync(resolve(source, 'extension.toml'), 'utf8');
writeFileSync(resolve(extension, 'extension.toml'), `${manifest}
[grammars.bloath_proof]
repository = "${pathToFileURL(parser).href}"
rev = "${git('rev-parse', 'HEAD')}"
`);
console.log(`In Zed, run "zed: install dev extension" and select ${extension}`);
