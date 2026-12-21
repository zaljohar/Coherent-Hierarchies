"use strict";
const $ = s => document.querySelector(s);
const canvas = $("#canvas"), inspector = $("#details"), ROOT = AUDIT.root;
const escapeHTML = text => String(text).replace(/[&<>"']/g, c => ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
const fmt = n => n.toLocaleString("en-US");
const labels = {verified:"Verified theorem",definition:"Definition",hypothesis:"Explicit hypothesis",
  standard:"Standard axiom",extra:"Additional axiom",conditional:"Uses extra axioms",sorry:"Depends on sorry"};
const palette = {verified:["#0b7659","#a6c8ba","#f8fffb"],definition:["#436b9b","#b1c5dd","#f6faff"],
  hypothesis:["#95580e","#dab273","#fff5dd"],standard:["#7151a2","#b9a8d8","#f6f1ff"],
  sorry:["#ac2840","#dc8296","#ffedf0"],extra:["#ad4816","#db995a","#fff1db"],conditional:["#ad4816","#db995a","#fff1db"]};
let nodes, viz, all, mainPaths, mode, focus, selected, target, page = 0, filter = "all";
const PAGE = 6;
const badge = row => row.status === "definition" ? row.kind : labels[row.status];
const byPriority = n => (nodes.get(n).project ? 0 : 4) + (nodes.get(n).kind === "theorem" ? 0 : 2)
  + (n.startsWith("_private.") || n.includes("._") ? 1 : 0);
const rank = (a,b) => byPriority(a)-byPriority(b) || a.localeCompare(b);
const short = row => AUDIT.proofLabels[row.name] || row.display.replace(/^StrictHomogeneity\.RealEmpty\.IntegerHierarchy\./,"").replace(/^StrictHomogeneity\./,"");
const descriptions = {"Boffa–ZF satisfiable": "The pure-language Boffa–ZF theory has a model."};
const hypothesisLabels = new Map(Object.entries(AUDIT.hypothesisLabels || {}));
const hypothesisText = h => hypothesisLabels.get(h.type) || `${h.name} : ${h.type}`;
const route = (view, n = ROOT, dest = "") => {
  const hash = "#" + view + (n === ROOT && !dest ? "" : "/" + encodeURIComponent(n)) +
    (dest ? "/" + encodeURIComponent(dest) : "");
  if(location.hash === hash) loadView();
  else location.hash = hash;
};

function tree(n) {
  const parents = new Map([[n,null]]), pending = [n];
  for(let i=0; i<pending.length; ++i) {
    const k = pending[i];
    for(const dep of nodes.get(k).deps) if(!parents.has(dep)) {
      parents.set(dep,k);
      pending.push(dep);
    }
  }
  return parents;
}

function paths(n, ends) {
  const parents = n === ROOT ? mainPaths : tree(n), seen = new Set(), pairs = [];
  for(let k of ends) {
    while(parents.get(k) && !seen.has(k)) {
      seen.add(k);
      pairs.push([parents.get(k),k]);
      k = parents.get(k);
    }
  }
  return pairs;
}

function edgeLabels(a,b) {
  const r = nodes.get(a);
  const kinds = [];
  if(r.typeDeps.includes(b)) kinds.push("type");
  if(r.valueDeps.includes(b)) kinds.push(r.kind === "theorem" ? "proof" : "value");
  if(r.extraDeps.includes(b)) kinds.push("structure");
  return kinds.join(" + ");
}

function layout() {
  const model = new Map([[focus,nodes.get(focus)]]);
  const local = ["deps","users"].includes(mode);
  let pairs = [], text = "";
  $("#filter").hidden = !local;
  $("#pager").hidden = true;
  $("nav").querySelectorAll("button").forEach(b => {
    b.classList.toggle("on", b.dataset.mode === mode);
    b.setAttribute("aria-pressed",b.dataset.mode === mode);
  });
  if(mode === "overview") {
    pairs = AUDIT.overview.filter(([a]) =>
      canvas.clientWidth>=660 || a===ROOT);
    text = "Follow the arrows from the conclusion to its proof steps.";
  } else if(mode === "foundation") {
    pairs = focus===ROOT ? [...AUDIT.foundations] : paths(focus, nodes.get(focus).axioms);
    text = "One shortest path to each axiom";
  } else if(mode === "path") {
    pairs = paths(focus, [target]);
    text = `${pairs.length} direct step${pairs.length===1?"":"s"} to ${nodes.get(target).display}`;
  } else {
    let neighbors = mode === "deps" ? nodes.get(focus).deps : nodes.get(focus).users;
    neighbors = neighbors.filter(n => {
      if(filter==="all") return true;
      if(filter==="theorems") return nodes.get(n).kind === "theorem";
      const [a,b] = mode==="deps" ? [focus,n] : [n,focus];
      return nodes.get(a)[filter+"Deps"].includes(b);
    }).sort(rank);
    const count = neighbors.length, start = PAGE * page;
    text = `${fmt(count)} ${mode==="deps" ? "dependencies" : "dependents"}`;
    if(count === 1) text = mode==="deps" ? "1 dependency" : "1 dependent";
    $("#pager").hidden = count<=PAGE;
    $("#page").textContent = `${start+1}–${Math.min(start+PAGE,count)}`;
    $("#prev").disabled = page===0;
    $("#next").disabled = start+PAGE>=count;
    pairs = neighbors.slice(start,start+PAGE).map(n => mode==="deps" ? [focus,n] : [n,focus]);
  }
  for(const [a,b] of pairs) {
    model.set(a,nodes.get(a)); model.set(b,nodes.get(b));
  }
  if(["overview","foundation"].includes(mode)) {
    nodes.get(focus).hypotheses.forEach((h,i) => {
      const key = `?hyp${i}`;
      model.set(key,{name:key,display:hypothesisText(h),status:"hypothesis",kind:"hypothesis",
                     source:nodes.get(focus).source, type:h.type, binder:h.name});
      pairs.push([focus,key]);
    });
    if(mode==="foundation" && !pairs.length) text = "No axioms or explicit hypotheses";
  }
  const result = $("#result");
  result.hidden = focus !== ROOT || !["overview","foundation"].includes(mode);
  result.textContent = result.hidden ? "" : AUDIT.statement;
  $("#context").textContent = text;
  $("#context").title = text;
  const keys = [...model.keys()], id = k => "n" + keys.indexOf(k);
  const dir = local ? "LR" : "TB";
  const dot = [`digraph { graph [rankdir=${dir}, bgcolor="transparent", pad=.1, nodesep=.29, ranksep=.48, ordering=out]`,
    'node [shape=box, fixedsize=true, label="", height=.79, width=2.47]',
    'edge [arrowsize=.68, penwidth=1.25, color="#7c9397",fontname="Arial",fontsize=10,fontcolor="#47616c"]'];
  for(const k of keys) {
    dot.push(`${id(k)} [id="${id(k)}"]`);
  }
  for(const [a,b] of pairs) {
    const label = model.get(b).type ? "assumes" : edgeLabels(a,b);
    const dashed = label==="assumes" || label==="type";
    dot.push(`${id(a)} -> ${id(b)} [label=" ${label} ", style=${dashed?"dashed":"solid"}]`);
  }
  dot.push("}");
  const svg = viz.renderSVGElement(dot.join("\n"));
  svg.setAttribute("role","group");
  svg.setAttribute("aria-label",text);
  // Preserve Graphviz's routing and positions. Use SVG text nodes for Lean names.
  for(const k of keys) drawNode(svg.querySelector("#"+id(k)), model.get(k));
  canvas.replaceChildren(svg);
  fit();
}

function svgElement(name,attrs,label) {
  const el = document.createElementNS("http://www.w3.org/2000/svg", name);
  for(const [k,v] of Object.entries(attrs)) el.setAttribute(k,v);
  if(label!==undefined) el.textContent = label;
  return el;
}

function drawNode(g,row) {
  const points = [...g.querySelector("polygon").points];
  const x = Math.min(...points.map(p=>p.x)), y = Math.min(...points.map(p=>p.y));
  const w = Math.max(...points.map(p=>p.x))-x, h = Math.max(...points.map(p=>p.y))-y;
  g.replaceChildren();
  g.setAttribute("transform", `translate(${x} ${y})`);
  g.setAttribute("tabindex",0); g.setAttribute("role","button");
  const conclusion = row.name===ROOT && focus===ROOT;
  const titleText = conclusion ? `${AUDIT.statement} · ${row.display}` : row.display;
  g.setAttribute("aria-label",`${titleText} · ${badge(row)}`);
  g.dataset.key=row.name;
  const [color,border,bg] = palette[row.status];
  const box = svgElement("rect",{width:w,height:h,rx:9,class:"box"});
  const title = svgElement("title",{},titleText);
  const dot = svgElement("circle",{cx:14,cy:16,r:3});
  const tag = svgElement("text",{x:22,y:19,"font-family":"Arial, sans-serif","font-size":8.6,
    "font-weight":"bold","letter-spacing":.85},(conclusion ? "Conclusion" :
      row.status === "verified" ? "Theorem" : badge(row)).toUpperCase());
  const named = hypothesisLabels.has(row.type);
  let name = conclusion ? AUDIT.conclusionLabel : named ? row.display : short(row);
  if(row.type && !named) name = `${row.binder} · ${row.type.replace(/^StrictHomogeneity\./,"")}`;
  if(!named && name.length>28) name = name.slice(0,10)+"…"+name.slice(-16);
  const text = svgElement("text",{x:11,y:40,
    "font-family":named ? "Arial, sans-serif" : "Consolas, Liberation Mono, monospace",
    "font-size":conclusion ? Math.min(14, 235/name.length) : named ? 12.5 : Math.min(13,244/name.length),"font-weight":600},name);
  g.append(title,box,dot,tag,text);
  const link = svgElement("a",{href:row.source,target:"_blank",rel:"noopener","aria-label":"Open source for "+row.display});
  link.append(svgElement("title",{},"Open Lean source on GitHub"),svgElement("rect",{x:w-28,y:2,width:26,height:26,fill:"transparent"}),
              svgElement("path",{d:`M${w-20} 19 l7 -7 m-7 0 h7 v7`,fill:"none",stroke:"currentColor","stroke-width":1.4}));
  link.onclick = event=>event.stopPropagation();
  if(row.source) g.append(link);
  g.repaint = () => {
    const active = selected === row.name;
    box.setAttribute("fill",active ? "#173e3c" : bg);
    box.setAttribute("stroke",active ? "#173e3c" : border);
    box.setAttribute("stroke-width",active ? "1.7":"1.2");
    for(const el of [dot,tag]) el.setAttribute("fill",active?"#9ce7c9":color);
    text.setAttribute("fill",active ? "white":"#163039");
    link.style.color=active?"white":color;
  };
  g.repaint();
  g.onclick = () => {
    if(dragged) return;
    selected = row.name;
    canvas.querySelectorAll(".node").forEach(el=>el.repaint());
    inspect(row);
  };
  g.ondblclick = e => { if(!row.type && !e.target.closest("a")) route("deps",row.name); };
  g.onkeydown = e => { if(e.target===g && ["Enter"," "].includes(e.key)){e.preventDefault(); dragged=false; g.onclick();} };
}


function sourceLink(row) {
  if(!row.source) return "";
  const file = row.module.split(".").at(-1)+".lean";
  return `<a class="source" href="${escapeHTML(row.source)}" target="_blank" rel="noopener">${escapeHTML(file)}${row.line?":"+row.line:""} <span class="external">↗</span></a>`;
}

function inspect(row) {
  const n = row.name;
  const e = escapeHTML;
  const badgeHTML = `<span class="badge ${row.status}">${e(badge(row))}</span>`;
  inspector.scrollTop = 0;
  if(row.type) {
    const named = hypothesisLabels.has(row.type);
    const premise = named
      ? `<p>${e(descriptions[row.display])} (See the exact Lean hypothesis below.)</p>
         <details><summary>Lean hypothesis</summary><pre>${focus===ROOT ? "" : e(row.binder)+" : "}${e(row.type)}</pre></details>`
      : `<p>This premise is supplied by the caller of <code>${e(nodes.get(focus).display)}</code>.</p>
         <pre>${e(row.type)}</pre>`;
    inspector.innerHTML = `${badgeHTML}<h1>${e(named ? row.display : row.binder)}</h1>
      ${premise}<p>${sourceLink(nodes.get(focus))}</p>
      <div class="actions"><button id="back">Inspect theorem</button></div>`;
    $("#back").onclick = ()=>route(mode,focus,target);
    return;
  }
  let origin = "";
  if(n===ROOT) origin = '<p class="summary">From satisfiability of Boffa–ZF, the same model satisfies the integer-indexed hierarchy, interprets full NF, has additional memberless objects, and realizes the stated external ordinal results.</p>';
  const traceButton = n!==ROOT && mainPaths.has(n) ? `<button data-action="trace">Trace from ${e(AUDIT.conclusionLabel)}</button>`:"";
  const section = (label, count, body) => `<section class="panel"><h3>${label} <span>${count}</span></h3>${body}</section>`;
  const rowButton = (k,tag,action,style="") => `<button class="row ${style}" data-action="${action}" data-name="${e(k)}"><span>${e(nodes.get(k).display)}</span><small>${e(tag)} →</small></button>`;
  let html = `${badgeHTML}<h1>${e(row.display).replaceAll(".", ".<wbr>")}</h1>${sourceLink(row)}${origin}
    ${row.name!==row.display?`<details><summary>Kernel name</summary><pre>${e(row.name)}</pre></details>`:""}
    <div class="actions"><button data-action="deps">Dependencies · ${fmt(row.deps.length)}</button>
    <button data-action="users">Used by · ${fmt(row.users.length)}</button>${traceButton}</div>`;
  if(row.hypotheses.length) {
    html += section("Explicit hypotheses",row.hypotheses.length,
      row.hypotheses.map(h=>`<div class="arg">${e(hypothesisText(h))}</div>`).join(""));
  }
  if(n===ROOT) {
    html += section("Conclusion","",'<p>The exact statement below is the verified same-model result, not an independent arithmetic consistency formalization.</p>');
  }
  if(row.kind!=="axiom") {
    html += section("Axiom dependencies",row.axioms.length,
      row.axioms.map(a=>rowButton(a,"Trace","path",nodes.get(a).status)).join("") ||
      "<p>No axioms in the dependency closure.</p>");
  }
  if(row.project && row.cachedAxioms.length!==row.axioms.length)
    html += `<p>This constructor’s imported cache lists ${row.cachedAxioms.length} axioms. Starting at the constructor and walking the entire inductive block gives ${row.axioms.length}.</p>`;
  const signature = `<pre>${e(row.signature)}</pre>`;
  html += row.hypotheses.some(h => hypothesisLabels.has(h.type))
    ? `<details class="panel"><summary>Exact Lean type</summary>${signature}</details>`
    : section("Lean type","",signature);
  const list = (label, keys) => keys.length ? `<details><summary>${label} · ${fmt(keys.length)}</summary>
      <div class="list">${[...keys].sort(rank).map(k=>rowButton(k,nodes.get(k).kind,"deps")).join("")}</div></details>`:"";
  if(row.deps.length) html += section("Direct references","",list("Type",row.typeDeps)+
    list(row.kind==="theorem"?"Proof term":"Value",row.valueDeps)+list("Structural",row.extraDeps));
  if(n===ROOT) html += section("Proof milestones",AUDIT.milestones.length,
    AUDIT.milestones.map(k=>rowButton(k,"Trace","path")).join(""));
  inspector.innerHTML=html;
  inspector.querySelectorAll("[data-action]").forEach(b=>b.onclick=()=>{
    const act = b.dataset.action;
    if(act==="trace") route("path",ROOT,n);
    else if(act==="path") route("path",n,b.dataset.name);
    else route(act,b.dataset.name || n);
  });
}

function loadView() {
  let parts;
  try {parts = location.hash.slice(1).split("/").map(decodeURIComponent);}
  catch {parts = [];}
  [mode,focus,target] = parts;
  if(!nodes.has(focus)) focus=ROOT;
  if(!["deps","users","foundation","path"].includes(mode) ||
    (mode==="path" && (!nodes.has(target)||!tree(focus).has(target)))) {
    mode="overview"; focus=ROOT;
  }
  selected = mode==="path" ? target : focus;
  page=0; filter="all"; $("#filter").value=filter;
  layout();
  inspect(nodes.get(selected));
}

function showInfo(audit) {
  const inmodal = $("#modal article");
  const stat = (label,n) => `<div class="row">${label}<b>${fmt(n)}</b></div>`;
  inmodal.innerHTML = audit ? `<h2>Proof audit</h2>
    <p>Lean 4.24 checked the hierarchy proof. Graph rows are extracted directly from the compiled environment, distinguishing type, value and structural references. Project theorem axiom closures are checked against Lean. No independent second exporter is claimed.</p>
    ${stat("Safe project declarations",AUDIT.project)}
    ${stat("Project theorem constants",AUDIT.theorems)}
    ${stat("Theorem constants reachable from " + ROOT + " (inclusive)",AUDIT.reachableTheorems)}
    ${stat("Declarations including library dependencies",AUDIT.total)}
    ${stat("Distinct dependency pairs",AUDIT.edges)}
    ${stat("Results depending on sorry",AUDIT.statuses.sorry||0)}
    ${stat("Additional project axioms",AUDIT.statuses.extra||0)}
    <p>Private and compiler-generated declarations are included. The root assumes satisfiability of Boffa–ZF; it combines the hierarchy, NF interpretation and external ordinal results.</p>
    <p><a href="https://zaljohar.github.io/HANSON-PROOF/">Explore the Hanson proof <span class="external">↗</span></a></p>
    <h3>Verification data</h3>
    <a href="audit.json" target="_blank">Audit JSON <span class="external">↗</span></a><a href="graph.ndjson.gz" download>Graph data ↓</a>
    <p>Commit <a href="${$("#github").href}" target="_blank">${AUDIT.sha.slice(0,8)} <span class="external">↗</span></a></p>` :
    `<h2>Reading the graph</h2>
    <p>Arrows lead from a declaration to a direct reference. Edge labels distinguish its type, proof or value, and structural references such as constructor rules. An “assumes” edge marks a local premise.</p>
    <p>The implication above the graph reads from hypothesis to conclusion. Follow arrows from the same-model theorem to see its dependencies.</p>
    <p>The overview shows selected paths. Select a node to inspect it, double-click to open its dependencies, or use <span class="external">↗</span> to open the Lean source. Generated names without line metadata link to the defining module.</p>
    <p>Use Foundations to follow one shortest path to each axiom. A theorem’s own hypotheses are local to its statement. Other theorems can discharge them.</p>
    <p>Drag to pan, scroll to zoom, and use the percentage control to fit the view. Press / to search by name or module.</p>
    <h3>Trust markers</h3>
    <p>Verified theorems use at most Lean’s three allowed axioms. Orange marks additional axioms and affected results. Red marks any use of sorry, including indirect uses.</p>
    <p>Rendered with <a href="https://graphviz.org/" target="_blank">Graphviz</a> via <a href="https://viz-js.com/" target="_blank">Viz.js</a></p>`;
  inmodal.insertAdjacentHTML("beforeend",'<p><a href="foundations.svg" target="_blank">Foundation SVG <span class="external">↗</span></a><a href="foundations.dot" download>DOT ↓</a></p>');
  $("#modal").showModal();
}

let dx=0,dy=0,zoom=1,baseZoom=1,dragged=false;
function transform() {
  const svg = canvas.querySelector("svg");
  if(!svg) return;
  svg.style.transform=`translate(${dx}px,${dy}px) scale(${zoom})`;
  $("#fit").textContent = Math.round(zoom/baseZoom*100)+"%";
}
function fit() {
  const svg = canvas.querySelector("svg");
  if(!svg) return;
  const {width,height} = svg.viewBox.baseVal;
  svg.setAttribute("width",width); svg.setAttribute("height",height);
  baseZoom = zoom = Math.min((canvas.clientWidth-26)/width,(canvas.clientHeight-20)/height,1.65);
  dx = (canvas.clientWidth-zoom*width)/2;
  dy = (canvas.clientHeight-zoom*height)/2;
  transform();
}
function scaleBy(factor,x=canvas.clientWidth/2,y=canvas.clientHeight/2) {
  const next = Math.min(Math.max(zoom*factor,.35*baseZoom),Math.max(3.5,baseZoom*5));
  dx=x-(x-dx)*next/zoom; dy=y-(y-dy)*next/zoom;
  zoom=next; transform();
}
function installControls() {
  const input = $("#search"), results = $("#results");
  let match = [], current=0;
  function hide(){results.hidden=true;}
  function choose(n) {
    if(!n) return;
    hide(); input.value=""; input.blur(); route("deps",n);
  }
  function search() {
    const q = input.value.trim().toLowerCase();
    if(q) {
      const score = r => r.key===q ? -20 : r.key.endsWith("."+q) ? -10 :
        r.key.startsWith(q) ? -4 : r.key.includes(q) ? 0 : 8;
      match=all.filter(r=>r.search.includes(q)).sort((a,b)=>score(a)-score(b)||rank(a.name,b.name))
        .slice(0,50).map(r=>r.name);
    } else match=AUDIT.targets;
    current=0;
    results.hidden=false;
    results.innerHTML=`<p>${q ? match.length===50 ? "First 50 matches" : match.length+" matches" : "Verification targets"}</p>`;
    match.forEach((n,i)=>{
      const b=document.createElement("button"), r=nodes.get(n);
      b.classList.toggle("active",i===current);
      b.innerHTML=escapeHTML(r.display)+`<small>${escapeHTML(r.kind+" · "+r.module)}${r.line?":"+r.line:""}</small>`;
      b.title=n;
      b.onclick=()=>choose(n); results.append(b);
    });
    results.scrollTop=0;
  }
  input.oninput=input.onfocus=search;
  input.onkeydown=e=>{
    if(e.key==="Escape"){hide();input.blur();return;}
    if(e.key==="Enter"){choose(match[current]);return;}
    if(!["ArrowDown","ArrowUp"].includes(e.key)||!match.length) return;
    e.preventDefault();
    current=(current+(e.key==="ArrowUp"?-1:1)+match.length)%match.length;
    results.querySelectorAll("button").forEach((b,i)=>b.classList.toggle("active",current===i));
    results.querySelector(".active").scrollIntoView({block:"nearest"});
  };
  document.addEventListener("pointerdown",e=>{if(!$("#finder").contains(e.target))hide();});
  document.addEventListener("focusin",e=>{if(!$("#finder").contains(e.target))hide();});
  document.addEventListener("keydown",e=>{
    if(e.key==="/" && !$("#modal").open && e.target!==input){e.preventDefault();input.focus();}
  });
  document.querySelectorAll("nav button").forEach(b=>b.onclick=()=>{
    const m=b.dataset.mode;
    route(m,m==="overview" ? ROOT : nodes.has(selected) ? selected : focus);
  });
  $("#filter").onchange=e=>{filter=e.target.value;page=0;selected=focus;layout();inspect(nodes.get(focus));};
  const movePage=d=>{page+=d;selected=focus;layout();inspect(nodes.get(focus));};
  $("#next").onclick=()=>movePage(1); $("#prev").onclick=()=>movePage(-1);
  $("#help").onclick=()=>showInfo(false);
  $("#audit").onclick=()=>showInfo(true);
  $("#close").onclick=()=>$("#modal").close();
  $("#fit").onclick=fit;
  $("#minus").onclick=()=>scaleBy(1/1.25);
  $("#plus").onclick=()=>scaleBy(1.25);
  $("#save").onclick=()=>{
    const svg=canvas.querySelector("svg").cloneNode(true);
    svg.removeAttribute("style");
    if(!$("#result").hidden) {
      const {width,height}=svg.viewBox.baseVal;
      svg.setAttribute("viewBox",`0 -34 ${width} ${height+34}`);
      svg.setAttribute("height",height+34);
      svg.append(svgElement("text",{x:width/2,y:-11,"text-anchor":"middle",fill:"#153e38",
        "font-family":"Georgia,serif","font-size":16,"font-weight":"bold"},AUDIT.statement));
    }
    const a=document.createElement("a");
    a.href=URL.createObjectURL(new Blob([new XMLSerializer().serializeToString(svg)],{type:"image/svg+xml"}));
    a.download="coherent-hierarchy-"+mode+".svg"; a.click();
    setTimeout(()=>URL.revokeObjectURL(a.href),5000);
  };
  let start=null;
  canvas.onpointerdown=e=>{
    dragged=false;
    if(e.button!==0||e.target.closest("a")) return;
    start=[e.clientX-dx,e.clientY-dy];
  };
  canvas.onpointermove=e=>{
    if(!start) return;
    const x=e.clientX-start[0],y=e.clientY-start[1];
    if(!dragged && Math.hypot(x-dx,y-dy)<4) return;
    dragged=true; canvas.setPointerCapture(e.pointerId);
    canvas.classList.add("drag");dx=x;dy=y;transform();
  };
  canvas.onpointerup=canvas.onpointercancel=()=>{start=null;canvas.classList.remove("drag");};
  canvas.addEventListener("wheel",e=>{
    e.preventDefault();
    const rect=canvas.getBoundingClientRect();
    scaleBy(e.deltaY>0?1/1.12:1.12,e.clientX-rect.left,e.clientY-rect.top);
  },{passive:false});
  let compact = canvas.clientWidth < 660;
  new ResizeObserver(()=>{
    if(mode==="overview" && compact !== (canvas.clientWidth<660)) {
      compact=!compact;
      selected=ROOT;
      layout(); inspect(nodes.get(ROOT));
    } else fit();
  }).observe(canvas);
  window.addEventListener("hashchange",loadView);
}

async function init() {
  $("#github").href=`https://github.com/${AUDIT.repo}/tree/${AUDIT.sha}`;
  const bytes=Uint8Array.from(atob(DATA),c=>c.charCodeAt(0));
  const stream=new Blob([bytes]).stream().pipeThrough(new DecompressionStream("gzip"));
  const [raw,engine]=await Promise.all([new Response(stream).text(),Viz.instance()]);
  viz=engine;
  all=raw.trimEnd().split("\n").map(line=>JSON.parse(line));
  nodes=new Map(all.map(r=>[r.name,r]));
  for(const row of all) {
    row.deps=[...new Set([...row.typeDeps,...row.valueDeps,...row.extraDeps])].sort();
    row.users=[];
    row.key=row.display.toLowerCase();
    row.search=(row.name+" "+row.display+" "+row.module+" "+(AUDIT.proofLabels[row.name] || "")).toLowerCase();
    if(row.name===ROOT) row.search+=" "+AUDIT.statement.toLowerCase();
  }
  for(const row of all) for(const k of row.deps) nodes.get(k).users.push(row.name);
  mainPaths=tree(ROOT);
  if(mainPaths.size!==AUDIT.reachable || nodes.size!==AUDIT.total) throw Error("Graph count mismatch");
  installControls();
  loadView();
}
init().catch(err=>{
  console.error(err);
  $("#context").innerHTML='Unable to load the explorer. <a href="foundations.svg">Open the static source-linked graph</a>';
});

