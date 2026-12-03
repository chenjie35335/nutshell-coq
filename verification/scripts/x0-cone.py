#!/usr/bin/env python3
"""Extract the corrected export's exact original-x0 driver cone."""
import re,json,hashlib,argparse
from pathlib import Path
parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--check',action='store_true');args=parser.parse_args()
v=Path(__file__).resolve().parents[1];model=(v/'proof/NutCoreModel.v').read_text();flat=(v/'NutCore.lo.fir').read_text()
ids={n.split(':',1)[1]:int(i) for i,n in (x.split('\t',1) for x in (v/'reports/identifiers.tsv').read_text().splitlines()) if n.startswith('NutCore:')}
asts={};decls={}
for m in re.finditer(r'^Definition lo_module_0_stmt_(\d+) : fstmt VarOrder.T := (.*)\.$',model,re.M):
 pos=int(m[1]);ast=m[2];n=re.match(r'\(@(Snode|Sfcnct|Swire) VarOrder.T \((\d+)%num\)',ast)
 if n:
  (decls if n[1]=='Swire' else asts)[int(n[2])]=(pos,ast)
ds={}
for line in flat.splitlines():
 m=re.match(r'\s*node (\w+) = (.*?)(?: @\[|$)',line) or re.match(r'\s*(\w+) <= (.*?)(?: @\[|$)',line)
 if m:ds[m[1]]=m[2]
frontier=['backend_wbu_checker_io_instCommit_valid','backend_wbu_checker_specCore_trans_now_reg_0'];seen=set();order=[]
def walk(n):
 if n in seen or n in frontier:return
 seen.add(n)
 for x in re.findall(r'\bbackend_\w+',ds[n]):walk(x)
 order.append(n)
walk('backend_wbu_checker__T_83')
rows=[dict(name=n,id=ids[n],position=asts[ids[n]][0],ast=asts[ids[n]][1],expression=ds[n],declaration=decls.get(ids[n])) for n in order]
assert re.search(r'Definition lo_assert_77_predicate .* := \(@Eref VarOrder.T \('+str(ids['backend_wbu_checker__T_83'])+r'%num\)\)\.',model)
assert 'Definition lo_assert_backend_wbu_checker_assert_20_77 ' in model
if args.check:
    proof=(v/'proof/X0Cone.v').read_text()
    selected=re.search(r'Definition x0_cone : seq C.stmt := \[::(.*?)\]\.',proof,re.S)[1]
    assert [int(x) for x in re.findall(r'lo_module_0_stmt_(\d+)',selected)]==[r['position'] for r in rows]
    original=(v/'proof/OriginalX0Assertion.v').read_text()
    positions=re.search(r'Definition x0_positions : seq nat := \[::(.*?)\]\.',original,re.S)[1]
    assert [int(x) for x in positions.split(';')]==[r['position'] for r in rows]
(v/'reports/x0-cone.json').write_text(json.dumps(dict(low_firrtl_sha256=hashlib.sha256(flat.encode()).hexdigest(),model_sha256=hashlib.sha256(model.encode()).hexdigest(),original_label="backend_wbu_checker_assert_20",generated_assertion=77,frontier=frontier,cone=rows),indent=2)+'\n')
print('\n'.join(f'{i}: {x["name"]} id{x["id"]} pos{x["position"]} {x["ast"][:30]}' for i,x in enumerate(rows)))
