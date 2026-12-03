#!/usr/bin/env python3
"""Trace actual IBF101 Snode dependencies to declared wires/registers."""
import hashlib,json,re
from pathlib import Path
root=Path(__file__).resolve().parents[1]
model=(root/'proof/NutCoreModel.v').read_text()
ids={int(i):name.split(':',1)[1] for i,name in (line.split('\t',1) for line in (root/'reports/identifiers.tsv').read_text().splitlines()) if name.startswith('NutCore:')}
nodes={}
for m in re.finditer(r'^Definition lo_module_0_stmt_(\d+) : fstmt VarOrder.T := (.*)\.$',model,re.M):
 ast=m[2];sink=re.match(r'\(@Snode VarOrder.T \((\d+)%num\)',ast)
 if sink:nodes[int(sink[1])]=dict(position=int(m[1]),ast=ast,refs=[int(i) for i in re.findall(r'\(@Eref VarOrder.T \((\d+)%num\)\)',ast)])
byname={n:i for i,n in ids.items()}
visited=set();frontier=set()
def visit(i):
 if i in visited or i in frontier:return
 if i not in nodes:frontier.add(i);return
 visited.add(i)
 for r in nodes[i]['refs']:visit(r)
visit(byname['frontend_ibf__T_5']);visit(byname['frontend_ibf__T_7'])
rows=[dict(id=i,name=ids[i],**nodes[i]) for i in sorted(visited,key=lambda i:nodes[i]['position'])]
print(json.dumps(dict(model_sha256=hashlib.sha256(model.encode()).hexdigest(),predicate=byname['frontend_ibf__T_5'],enable=byname['frontend_ibf__T_7'],cone=rows,frontier=[dict(id=i,name=ids[i]) for i in sorted(frontier)],boundary='Full IBF-local Snode cone; no upstream pipeline/cache/predictor reachability claim.'),indent=2))
