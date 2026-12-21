"""Build a self-contained Graphviz explorer from the checked Lean environment."""
import argparse
import base64
from collections import Counter, defaultdict, deque
import gzip
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
from urllib.parse import quote
import xml.etree.ElementTree as ET



HERE = Path(__file__).resolve().parent
THEORY = "StrictHomogeneity.RealEmpty.IntegerHierarchy."
ROOT = THEORY + "auditO7"
CONCLUSION_LABEL = "Hierarchy + NF + ordinals"
STATEMENT = "Boffa–ZF satisfiable ⇒ coherent hierarchy + full NF + ordinal results"
PROOF_LABELS = {THEORY + n: label for n,label in {
    "auditD7": "Hierarchy + NF + extra atoms",
    "boffa_to_integer_and_NF": "Same-model NF interpretation",
    "boffa_to_consistency": "Hierarchy satisfiability",
    "Data.infinitely_many_extra": "Extra memberless objects",
    "Data.coherent_ordinal_finite": "Coherent ordinals finite",
    "Data.canonicalEquiv_order": "Canonical order type ω",
    "Data.no_set_of_canonical": "No ambient ordinal collection",
    "Data.weak_ordinal_not_linear": "Weak representatives not linear",
    "Data.well_order_finite": "Well-ordered subsets finite",
}.items()}
OVERVIEW = [THEORY+n for n in ("auditD7","Data.coherent_ordinal_finite","Data.canonicalEquiv_order","Data.no_set_of_canonical")]
MILESTONES = OVERVIEW + [THEORY+n for n in ("boffa_to_integer_and_NF","Data.infinitely_many_extra","Data.well_order_finite")]
TARGETS = [ROOT, THEORY+"boffa_to_consistency", THEORY+"Data.weak_ordinal_not_linear",
           *[THEORY+"auditD"+str(i) for i in range(1,8)], *[THEORY+"auditO"+str(i) for i in range(1,7)],
           *[THEORY+"hostile_"+n for n in ("unique_empty","global_automorphism","omega_order","weak_linearity","ambient_ordinal_collection")]]
BASE = {"Classical.choice", "propext", "Quot.sound"}
FIELDS = ("typeDeps", "valueDeps", "extraDeps")


def require(ok, why):
    if not ok:
        raise ValueError(why)


def read_rows(path):
    nodes = {}
    with path.open(encoding="utf8") as src:
        for i, line in enumerate(src, 1):
            try:
                row = json.loads(line[line.index("{"):])
            except ValueError as exc:
                raise ValueError(f"Invalid extractor output on line {i}: {line[:160]}") from exc
            name = row["name"]
            require(name not in nodes, f"Duplicate declaration {name}")
            nodes[name] = row
    return nodes


def deps(row):
    return set().union(*(row[f] for f in FIELDS))


def traverse(nodes, root):
    """A breadth-first predecessor tree. Keep the original graph, including cycles."""
    parent = {root: None}
    todo = deque([root])
    while todo:
        x = todo.popleft()
        for y in sorted(deps(nodes[x])):
            if y not in parent:
                parent[y] = x
                todo.append(y)
    return parent


def status(kind, axioms):
    if "sorryAx" in axioms:
        return "sorry"
    if set(axioms) - BASE:
        return "extra" if kind == "axiom" else "conditional"
    if kind == "axiom":
        return "standard"
    return "verified" if kind == "theorem" else "definition"


def classify(nodes):
    """Propagate axioms backwards along all references, including structural cycles."""
    rev = defaultdict(list)
    for name, row in nodes.items():
        for dep in deps(row):
            require(dep in nodes, f"Unresolved edge {name} -> {dep}")
            rev[dep].append(name)
    used = defaultdict(set)
    for n, row in nodes.items():
        if row["kind"] != "axiom":
            continue
        todo = [n]
        while todo:
            x = todo.pop()
            if n not in used[x]:
                used[x].add(n)
                todo.extend(rev[x])
    for name, row in nodes.items():
        if row["project"]:
            require(set(row["axioms"]) == used[name],
                    f"Axiom mismatch for {name}: Lean {row['axioms']}, graph {used[name]}")
        row["axioms"] = sorted(used[name])
        row["status"] = status(row["kind"], used[name])


def check_audit(nodes, project):
    root = nodes[ROOT]
    require(root["kind"]=="theorem" and root["status"]=="verified", "Root not verified")
    require(len(root["hypotheses"])==1 and "BoffaZF" in root["hypotheses"][0]["type"], "Unexpected source hypothesis")
    local = [n for n,r in nodes.items() if r["project"]]
    thms = [n for n in local if nodes[n]["kind"]=="theorem"]
    reachable = traverse(nodes, ROOT)
    require(all(n in reachable for n in MILESTONES), "Unreachable milestone")
    require(all(n in nodes and nodes[n]["status"]=="verified" for n in TARGETS), "Missing audit theorem")
    require(set(root["axioms"])==BASE, "Unexpected root axioms")
    require(all(nodes[n]["status"] in {"verified","definition"} for n in local), "Unexpected project axiom")
    for p in ("integer-locks.txt","semantic-audits.txt","ordinal-semantic-audits.txt","adversarial-audits.txt"):
        require((project/"verification"/p).is_file(), "Missing verification receipt "+p)
    require(sum(line.startswith("PASS L") for line in (project/"verification/integer-locks.txt").read_text().splitlines())==5,"Five locks required")
    for p,count in (("semantic-audits.txt",7),("ordinal-semantic-audits.txt",7),("adversarial-audits.txt",5)):
        require(sum(line.startswith("PASS ") for line in (project/"verification"/p).read_text().splitlines())==count,"Audit receipt mismatch: "+p)
    return {"root":ROOT,"project":len(local),"theorems":len(thms),"total":len(nodes),
        "edges":sum(len(deps(r)) for r in nodes.values()),"reachable":len(reachable),
        "reachableTheorems":sum(n in reachable for n in thms),
        "statement":STATEMENT,"conclusionLabel":CONCLUSION_LABEL,"hypotheses":root["hypotheses"],
        "axioms":root["axioms"],"hypothesisLabels":{root["hypotheses"][0]["type"]:"Boffa–ZF satisfiable"},
        "proofLabels":PROOF_LABELS,"statuses":dict(Counter(nodes[n]["status"] for n in local)),
        "targets":list(dict.fromkeys(TARGETS)),"milestones":MILESTONES}

def add_sources(nodes, project, url):
    packages = json.loads((project / "lake-manifest.json").read_text())["packages"]
    modules = {}
    for r in nodes.values():
        module = r["module"]
        rel = module.replace(".", "/") + ".lean"
        if module not in modules:
            modules[module] = ("", 0)
            if (project / rel).is_file():
                length = len((project / rel).read_text().splitlines())
                modules[module] = (url + "/" + quote(rel), length)
            else:
                for pkg in packages:
                    if (project / ".lake/packages" / pkg["name"] / rel).is_file():
                        base = pkg["url"].removesuffix(".git")
                        modules[module] = (f"{base}/blob/{pkg['rev']}/{quote(rel)}", 0)
                        break
                else:
                    if module.split(".")[0] in {"Init", "Lean", "Std", "Lake"}:
                        version = (project / "lean-toolchain").read_text().strip().split(":")[-1]
                        modules[module] = (f"https://github.com/leanprover/lean4/blob/{version}/src/lean/{quote(rel)}", 0)
        link, length = modules[module]
        if r["project"]:
            require(length and 0 <= r["line"] <= length, f"Invalid source for {r['name']}")
        r["source"] = link + (f"#L{r['line']}" if link and r["line"] else "")



def trace(parents, targets):
    """Union of shortest paths, without inventing edges between milestones."""
    edges = []
    included = set()
    for name in targets:
        while name not in included:
            included.add(name)
            parent = parents[name]
            if parent is None:
                break
            edges.append((parent, name))
            name = parent
    return sorted(edges)


def dot_quote(text):
    return json.dumps(text, ensure_ascii=False)


def static_graph(nodes, edges, out, statement):
    """A printable and script-free graph of the root and its foundations."""
    lines = ['digraph proof {', 'graph [ranksep=0.48,nodesep=0.26,pad=0.3,bgcolor="#fafbf9"];',
             'node [style="filled,rounded",shape=box,fontname="DejaVu Sans",fontsize=10,'
             'fontcolor="#142c3a",color="#a2b5be",margin="0.16,0.12"];',
             'edge [color="#738695",arrowsize=0.65,fontname="DejaVu Sans",fontsize=9];']
    lines.append(f'graph [labelloc=t,label={dot_quote(statement)},fontname="DejaVu Sans Bold",'
                 'fontsize=15,fontcolor="#143d38"];')
    selected = sorted({n for edge in edges for n in edge})
    colors = {"verified": "#d6f4e7", "standard": "#e9e3fa", "extra": "#ffe9b8",
              "sorry": "#ffdeda", "conditional": "#fff0dd"}
    for n in selected:
        row = nodes[n]
        fill = colors.get(row["status"], "#e5edf4")
        title = "Conclusion\n" + CONCLUSION_LABEL if n == ROOT else PROOF_LABELS.get(n, row["display"])
        lines.append(f'{dot_quote(n)} [label={dot_quote(title)},tooltip={dot_quote(n)},fillcolor="{fill}",'
                     f'URL={dot_quote(row["source"])},target="_blank"];')
    for x, y in edges:
        require(y in deps(nodes[x]), f"Nonexistent edge {x} -> {y}")
        kinds = [label for f, label in zip(FIELDS, ("type", "term", "structure")) if y in nodes[x][f]]
        lines.append(f'{dot_quote(x)} -> {dot_quote(y)} [label="{"+".join(kinds)}"];')
    h = nodes[ROOT]["hypotheses"][0]
    label = "Boffa–ZF satisfiable"
    lines.append(f'hyp [label={dot_quote(label)},fillcolor="#ffefca",URL={dot_quote(nodes[ROOT]["source"])},target="_blank"];')
    lines.append(f'{dot_quote(ROOT)} -> hyp [style=dashed,label="assumes"];')
    lines.append("}")
    dot = "\n".join(lines)
    (out / "foundations.dot").write_text(dot)
    svg = subprocess.check_output(["dot", "-Tsvg"], input=dot.encode())
    xml = ET.fromstring(svg)
    require({label, CONCLUSION_LABEL, statement} <= set(xml.itertext()),
            "Missing relative consistency statement in the foundation SVG")
    links = {e.get("{http://www.w3.org/1999/xlink}href") for e in xml.iter()}
    for n in selected:
        require(not nodes[n]["source"] or nodes[n]["source"] in links, f"No SVG link for {n}")
    (out / "foundations.svg").write_bytes(svg)


def build_site(nodes, stats, out):
    out.mkdir(parents=True, exist_ok=True)
    parents = traverse(nodes, ROOT)
    # Put the ZF → ZFC step first, keeping every edge pointed at a dependency.
    stats["overview"] = trace(parents, OVERVIEW)
    stats["foundations"] = trace(parents, stats["axioms"])
    static_graph(nodes, stats["foundations"], out, stats["statement"])
    # Keep a portable machine-readable export and an offline copy for file:// browsers.
    raw = "".join(json.dumps(row, ensure_ascii=False, separators=(",", ":")) + "\n"
                  for _, row in sorted(nodes.items())).encode()
    compressed = gzip.compress(raw, compresslevel=6, mtime=0)
    stats["graphSha256"] = hashlib.sha256(compressed).hexdigest()
    (out / "graph.ndjson.gz").write_bytes(compressed)
    (out / "audit.json").write_text(json.dumps(stats, ensure_ascii=False, indent=2) + "\n")
    (out / "graph.js").write_text("const AUDIT=" + json.dumps(stats) +
                                  ";\nconst DATA='" + base64.b64encode(compressed).decode() + "';\n")
    for file in ("index.html", "explorer.js", "style.css", "mark.svg"):
        shutil.copyfile(HERE / file, out / file)
    shutil.copyfile(HERE / "node_modules/@viz-js/viz/dist/viz-global.js", out / "viz.js")
    print(json.dumps(stats, ensure_ascii=False, indent=2))
    print("GRAPH_AUDIT_PASS")



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("project", "rows", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--repo", required=True)
    parser.add_argument("--sha", required=True)
    args = parser.parse_args()
    require(re.fullmatch(r"[\w.-]+/[\w.-]+", args.repo), "Expected owner/repository")
    require(args.sha == "main" or re.fullmatch("[0-9a-f]{40}", args.sha), "Use a complete Git commit SHA (or main for a source archive)")
    nodes = read_rows(args.rows)
    classify(nodes)
    stats = check_audit(nodes, args.project)
    stats.update(repo=args.repo, sha=args.sha)
    add_sources(nodes, args.project, f"https://github.com/{args.repo}/blob/{args.sha}")
    require(all(r["source"] for r in nodes.values() if r["project"]), "Missing project source module")
    stats["projectLineLinks"] = sum(bool(r["line"]) for r in nodes.values() if r["project"])
    build_site(nodes, stats, args.out)


if __name__ == "__main__":
    main()

