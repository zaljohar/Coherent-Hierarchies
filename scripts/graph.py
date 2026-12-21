"""Render the compiler-extracted declaration dependency graph and its module projection."""
import collections, json, pathlib, subprocess
base = pathlib.Path('verification')
out = pathlib.Path('site')
out.mkdir(exist_ok=True)
edges = sorted(set(tuple(line.split('\t')) for line in (base/'integer-dependencies.tsv').read_text().splitlines() if line))
modules = dict(line.split('\t') for line in (base/'integer-modules.tsv').read_text().splitlines() if line)
nodes = sorted({n for e in edges for n in e})
project = {n for n in nodes if modules.get(n, '').startswith('StrictHomogeneity.')}
def module(n):
    return modules.get(n, 'External (Lean / Mathlib)')
md = sorted({(module(a), module(b)) for a,b in edges if module(a)!=module(b)})
def q(s): return json.dumps(s)
dot = 'digraph Dependencies {\nrankdir=LR; graph [bgcolor="white"]; node [shape=box, fontsize=10, fontname="Arial"];\n'
for a,b in md: dot += f'{q(a)} -> {q(b)};\n'
dot += '}\n'
(out/'module-dependencies.dot').write_text(dot)
subprocess.run(['dot','-Tsvg',str(out/'module-dependencies.dot'),'-o',str(out/'module-dependencies.svg')],check=True)
# Full declaration graph including external boundary nodes.
(out/'declaration-dependencies.dot').write_text('digraph Dependencies {\n'+''.join(f'{q(a)} -> {q(b)};\n' for a,b in edges)+'}\n')
data = {'nodes':nodes, 'edges':edges,'modules':modules}
(out/'declaration-dependencies.json').write_text(json.dumps(data,separators=(',',':')))
template = pathlib.Path('scripts/graph.html').read_text()
(out/'index.html').write_text(template.replace('/* GRAPH_DATA */',json.dumps(data,separators=(',',':')).replace('</','<\\/')))
print(f'PASS: {len(nodes)} declarations, {len(project)} project declarations, {len(edges)} direct expression references, {len(md)} intermodule edges.')
