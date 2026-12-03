import re,json,hashlib,argparse
from pathlib import Path
parser=argparse.ArgumentParser(description='Audit the actual ADD output type dependency cone.');parser.add_argument('--check',action='store_true');args=parser.parse_args()
v=Path(__file__).resolve().parents[1];model=(v/'proof/NutCoreModel.v').read_text();nodes={}
for m in re.finditer(r'^Definition lo_module_0_stmt_(\d+) : fstmt VarOrder.T := \(@Snode VarOrder.T \((\d+)%num\) (.*)\)\.$',model,re.M):nodes[int(m[2])]=(int(m[1]),m[3])
front={41619:('uint',64),41618:('uint',64),41614:('uint',39)};types=dict(front);order=[];deps={}
def operands(body):
 return [('ref',int(m[2])) if m[2] else ('const',('uint',int(m[3]))) for m in re.finditer(r'(@Eref VarOrder.T \((\d+)%num\))|@Econst VarOrder.T \(Fuint (\d+)\)',body)]
def infer(n):
 if n in types:return types[n]
 pos,body=nodes[n];ops=operands(body)
 if body.startswith('(@Emux'):ops=ops[1:];kind='mux'
 elif body.startswith('(@Eprim_unop'):
  op=re.search(r'@Eprim_unop VarOrder.T \((\w+) (\d+)(?: (\d+))?\)',body);kind=op[1]
  if kind in ['Uextr','Uhead']:ops=[]
 elif body.startswith('(@Eprim_binop'):
  kind=re.search(r'@Eprim_binop VarOrder.T (\(Bcomp \w+\)|\w+)',body)[1]
  if kind.startswith('(Bcomp'):ops=[]
  if kind in ['Bdshr','Bdiv','Brem']:ops=ops[:1]
 elif body.startswith('(@Ecast'):kind=re.search(r'@Ecast VarOrder.T (\w+)',body)[1]
 elif body.startswith('(@Eref'):kind='ref'
 elif body.startswith('(@Econst'):kind='const'
 else:raise ValueError(body)
 deps[n]=[x for k,x in ops if k=='ref'];ts=[infer(x) if k=='ref' else x for k,x in ops]
 if kind.startswith('(Bcomp'):t=('uint',1)
 elif kind=='Uextr':t=('uint',int(op[2])-int(op[3])+1)
 elif kind=='Uhead':t=('uint',int(op[2]))
 elif kind=='Utail':t=('uint',max(0,ts[0][1]-int(op[2])))
 elif kind in ['AsUInt','AsSInt']:t=('uint' if kind=='AsUInt' else 'sint',ts[0][1])
 elif kind in ['ref','const','Bdshr','Bdiv','Brem']:t=ts[0]
 elif kind=='Bcat':t=('uint',sum(x[1] for x in ts))
 elif kind in ['Badd','Bsub','Bxor','Band','Bor','mux']:
  assert len(ts)==2 and ts[0][0]==ts[1][0],(n,body,ts)
  t=(ts[0][0],max(x[1] for x in ts)+(1 if kind in ['Badd','Bsub'] else 0))
 else:raise ValueError((kind,body))
 types[n]=t;order.append(n);return t
targets=[45839,45837,45834,45810,45829,45826,45823,45819,45812,45742,45791,45836,45833,45831,45828,45825,45822,45818,45811,45741,45821]
for n in targets:infer(n)
selection=set([17028,17039,17040,17041,17042,17043,17044,17045,17046,17047,17048,17049,17050,17051,17052,17053,17054,17055,17061,17066,17139]+list(range(16999,17007)))
print('NODES',len(order));print('EXTRA',sorted(nodes[n][0] for n in order if nodes[n][0] not in selection));print('FRONTIER',front)
for n in order: print(n,nodes[n][0],types[n],deps[n])
(v/'reports/add-selection-types.json').write_text(json.dumps(dict(model_sha256=hashlib.sha256(model.encode()).hexdigest(),extra_relative_original_selection_and_adder=sorted(nodes[n][0] for n in order if nodes[n][0] not in selection),frontier=front,ordered_nodes=[dict(id=n,position=nodes[n][0],typ=types[n],dependencies=deps[n]) for n in order],targets=targets),indent=2)+'\n')

if args.check:
    source=(v/'proof/DUTAdd64SelectionTypes.v').read_text()
    positions=re.search(r'Definition add64_type_positions : seq nat := \[::(.*?)\]\.',source,re.S)[1]
    assert [int(x) for x in positions.split(';')]==[nodes[n][0] for n in order]
