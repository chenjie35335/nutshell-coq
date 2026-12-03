#!/usr/bin/env python3
"""Generate chunk-checked NutCore header guards; Python is not a proof premise."""
from pathlib import Path
import hashlib,json,re
root=Path(__file__).resolve().parents[1]
text=(root/'proof/NutCoreModel.v').read_text()
rows=[]
for m in re.finditer(r'^Definition lo_module_0_stmt_(\d+) : fstmt VarOrder.T := (.*)\.$',text,re.M):
 ast=m[2];kind=re.match(r'\(@(\w+)',ast)[1];ids=[int(x) for x in re.findall(r'\((\d+)%num\)',ast)]
 rows.append(dict(position=int(m[1]),kind=kind,ids=ids,ast=ast))
regs={r['ids'][0] for r in rows if r['kind']=='Sreg'}
ports=[(m[1],int(m[2])) for m in re.finditer(r'^Definition lo_module_0_port_\d+ .* := \(@F(input|output) VarOrder.T \((\d+)%num\)',text,re.M)]
def keys(r):
 kind,ids,ast=r['kind'],r['ids'],r['ast'];decl=[];drivers=[]
 if kind in ['Swire','Sreg','Snode']:decl=[ids[0]]
 elif kind=='Smem':
  decl=[ids[0]]
  for m in re.finditer(r'\(@mk_freader_port VarOrder.T '+r' '.join([r'\((\d+)%num\)']*4),ast):
   p=list(map(int,m.groups()));decl+=p;drivers.append(p[1])
  for m in re.finditer(r'\(@mk_fwriter_port VarOrder.T '+r' '.join([r'\((\d+)%num\)']*5),ast):decl+=list(map(int,m.groups()))
 elif kind not in ['Sfcnct','Sinvalid','Sskip']:raise ValueError(kind)
 if kind in ['Snode','Sfcnct','Sinvalid']:drivers=[ids[0]]
 keep=kind not in ['Sskip','Swire','Sreg'] and (kind not in ['Sfcnct','Sinvalid'] or ids[0] not in regs)
 return decl,drivers,drivers if keep else []
count=(len(rows)+127)//128
chunks=[]
for n in range(count):
 k=[keys(r) for r in rows[n*128:(n+1)*128]]
 chunks.append(tuple([x for ks in k for x in ks[col]] for col in range(3)))
portids=[i for _,i in ports];outputs=[i for direction,i in ports if direction=='output']
decl_owner={i:0 for i in portids};driver_owner={}
for n,(decl,drivers,pending) in enumerate(chunks,1):
 for key in decl:
  assert key not in decl_owner,('duplicate declaration',key)
  decl_owner[key]=n
 for key in drivers:
  assert key not in driver_owner,('duplicate driver',key)
  driver_owner[key]=n
maxkey=max(decl_owner.keys()|driver_owner.keys())
values=[(decl_owner.get(i,0),driver_owner.get(i,0)) for i in range(maxkey+1)]
runs=[]
for i,value in enumerate(values):
 if not runs or value!=runs[-1][1]:runs.append((i,value))
def owner_code(part):
 if len(part)==1:return f'({part[0][1][0]}%num,{part[0][1][1]}%num)'
 k=len(part)//2
 return f'(if N.ltb key {part[k][0]}%num then {owner_code(part[:k])} else {owner_code(part[k:])})'
# Parse exact source concatenation; its shape is rechecked by every aggregate theorem.
expr=re.search(r'^Definition lo_module_0_stmts : .*? := (.*?)\.$',text,re.M)[1]
tokens=re.findall(r'lo_module_0_stmts_chunk_\d+|\+\+|[()]',expr);at=0
def parse():
 global at
 token=tokens[at];at+=1
 if token!='(':return int(token.rsplit('_',1)[1])
 left=parse();assert tokens[at]=='++';at+=1;right=parse();assert tokens[at]==')';at+=1
 return left,right
tree=parse();assert at==len(tokens)
def render(t,leaf,join=lambda a,b:f'({a} ++ {b})'):
 if isinstance(t,int):return leaf(t)
 return join(render(t[0],leaf,join),render(t[1],leaf,join))
def seq(ids):return '[::'+';'.join(f'{i}%num' for i in ids)+']'
def chunk(n):return f'lo_module_0_stmts_chunk_{n}'
def pending(n):return f'segment_pending_chunk_{n}'
def key_leaf(n,col):return f'({["guard_chunk_declared","guard_chunk_drivers","guard_chunk_pending"][col]} guard_keys_{n})'
header='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel FastKeyCertificates FastLoEvaluation GuardKeyOwnership
 NutCoreStatic NutCoreSegmentCertificates NutCoreSegmentCode NutCoreSegmentPending.

(* Source model SHA256 MODELHASH. Each AST reflection leaf inspects at most
   128 statements. Global key uniqueness uses checked ownership ranges, not a
   full-AST VM or quadratic list-uniq computation. *)
Record guard_chunk_keys := GuardChunkKeys {
 guard_chunk_declared : seq VarOrder.T;
 guard_chunk_drivers : seq VarOrder.T;
 guard_chunk_pending : seq VarOrder.T
}.
Lemma guard_supported_join (left right : seq FC.stmt) :
 all FC.supported left = true -> all FC.supported right = true ->
 all FC.supported (left ++ right) = true.
Proof. move=> Left Right. rewrite all_cat Left Right. reflexivity. Qed.
Lemma guard_keys_join (extract : FC.stmt -> seq VarOrder.T) (left right : seq FC.stmt) lk rk :
 flatten (map extract left) = lk -> flatten (map extract right) = rk ->
 flatten (map extract (left ++ right)) = lk ++ rk.
Proof. move=> Left Right. rewrite map_cat flatten_cat Left Right. reflexivity. Qed.
'''.replace('MODELHASH',hashlib.sha256(text.encode()).hexdigest())
out=[header,f'Definition nut_guard_owners (key:VarOrder.T) : VarOrder.T * VarOrder.T := if N.ltb key {maxkey+1}%num then {owner_code(runs)} else (0%num,0%num).\n',
'Definition nut_guard_decl_owner key := (nut_guard_owners key).1.\nDefinition nut_guard_driver_owner key := (nut_guard_owners key).2.\n']
for n,ks in enumerate(chunks):
 out += [f'Definition guard_keys_{n} : guard_chunk_keys := GuardChunkKeys {seq(ks[0])} {seq(ks[1])} {seq(ks[2])}.\n',
 f'Lemma guard_supported_{n} : all FC.supported {chunk(n)} = true.\nProof. vm_compute. reflexivity. Qed.\n',
 f'Lemma guard_keys_cert_{n} : GuardChunkKeys (flatten(map FC.declared {chunk(n)})) (flatten(map FC.drivers {chunk(n)})) (flatten(map FC.drivers {pending(n)})) = guard_keys_{n}.\nProof. vm_compute. reflexivity. Qed.\n']
 for col,extract in enumerate(['declared','drivers','pending']):
  stmts=pending(n) if col==2 else chunk(n);getter='drivers' if col==2 else extract
  out +=[f'Lemma guard_{extract}_keys_{n} : flatten(map FC.{getter} {stmts}) = {key_leaf(n,col)}.\nProof. exact (f_equal guard_chunk_{extract} guard_keys_cert_{n}). Qed.\n']
 for col,name in enumerate(['decl','driver']):
  out +=[f'Lemma guard_{name}_fresh_{n} : fast_uniq {key_leaf(n,col)} = true.\nProof. vm_compute. reflexivity. Qed.\n',
  f'Lemma guard_{name}_owner_{n} : all (fun key => nut_guard_{name}_owner key == {n+1}%num) {key_leaf(n,col)} = true.\nProof. vm_compute. reflexivity. Qed.\n',
  f'Lemma guard_{name}_owned_{n} : guard_owned_range nut_guard_{name}_owner {n+1}%num {n+2}%num {key_leaf(n,col)}.\nProof. exact (guard_owned_leaf _ _ _ guard_{name}_fresh_{n} guard_{name}_owner_{n}). Qed.\n']
out += ['Lemma guard_all_known_from_inclusion keys known : List.incl keys known -> FC.all_known keys known = true.\nProof. move=> Included. unfold FC.all_known. apply/allP => key Member. apply FN.list_in_to_mem. apply Included. exact(FN.mem_to_list_in _ _ Member). Qed.\n',
'Lemma guard_inclusion_append_right {A:Type} (keys prefix suffix:seq A) : List.incl keys suffix -> List.incl keys (prefix ++ suffix).\nProof. move=> Included key Member. apply List.in_or_app. right. exact(Included key Member). Qed.\n']
out += ['Local Opaque '+' '.join([chunk(n) for n in range(count)]+[pending(n) for n in range(count)])+'.\n']
# Supported and AST-to-numeric-key tree proofs.
def supported_proof(t):
 if isinstance(t,int):return f'guard_supported_{t}'
 return f'(guard_supported_join _ _ {supported_proof(t[0])} {supported_proof(t[1])})'
def key_proof(t,col):
 name=['declared','drivers','pending'][col];extract='declared' if col==0 else 'drivers';source=pending if col==2 else chunk
 if isinstance(t,int):return f'guard_{name}_keys_{t}'
 l,r=t
 return f'(guard_keys_join FC.{extract} {render(l,source)} {render(r,source)} {render(l,lambda n:key_leaf(n,col))} {render(r,lambda n:key_leaf(n,col))} {key_proof(l,col)} {key_proof(r,col)})'
for col,name in enumerate(['declared','drivers','pending']):
 out.append(f'Definition nut_guard_{name}_keys : seq VarOrder.T := {render(tree,lambda n:key_leaf(n,col))}.\n')
 if col<2:
  out.append(f'Lemma nut_guard_{name}_keys_correct : flatten(map FC.{name} lo_module_0_stmts) = nut_guard_{name}_keys.\nProof. exact {key_proof(tree,col)}. Qed.\n')
 else:
  out +=[f'Lemma nut_guard_pending_repr : FC.pending lo_module_0_stmts = {render(tree,pending)}.\nProof. rewrite segment_pending_filter -segment_source_denote segment_filter_denote.\n transitivity (segment_denote segment_pending_table segment_source_tree); [apply segment_denote_ext; exact segment_pending_tag_table|reflexivity]. Qed.\n',
 f'Lemma nut_guard_pending_keys_correct : flatten(map FC.drivers (FC.pending lo_module_0_stmts)) = nut_guard_pending_keys.\nProof. rewrite nut_guard_pending_repr. exact {key_proof(tree,col)}. Qed.\n']
out += [f'Lemma nut_guard_supported : all FC.supported lo_module_0_stmts = true.\nProof. exact {supported_proof(tree)}. Qed.\n',
 f'Definition nut_guard_port_ids : seq VarOrder.T := {seq(portids)}.\nLemma nut_guard_port_ids_correct : map FC.port_id lo_module_0_ports = nut_guard_port_ids.\nProof. vm_compute. reflexivity. Qed.\n',
 'Lemma nut_guard_port_fresh : fast_uniq nut_guard_port_ids = true.\nProof. vm_compute. reflexivity. Qed.\n',
 'Lemma nut_guard_port_owner : all (fun key => nut_guard_decl_owner key == 0%num) nut_guard_port_ids = true.\nProof. vm_compute. reflexivity. Qed.\n',
 'Lemma nut_guard_port_owned : guard_owned_range nut_guard_decl_owner 0%num 1%num nut_guard_port_ids.\nProof. exact(guard_owned_leaf _ _ _ nut_guard_port_fresh nut_guard_port_owner). Qed.\n']
def limits(t):
 if isinstance(t,int):return t+1,t+2
 return limits(t[0])[0],limits(t[1])[1]
def owned_proof(t,col):
 name=['decl','driver'][col]
 if isinstance(t,int):return f'guard_{name}_owned_{t}'
 l,r=t;lo,mid=limits(l);mid2,hi=limits(r);assert mid==mid2
 return f'(guard_owned_join nut_guard_{name}_owner {lo}%num {mid}%num {hi}%num {render(l,lambda n:key_leaf(n,col))} {render(r,lambda n:key_leaf(n,col))} Logic.eq_refl Logic.eq_refl {owned_proof(l,col)} {owned_proof(r,col)})'
for col,name in enumerate(['decl','driver']):
 kind=['declared','drivers'][col]
 out.append(f'Lemma nut_guard_{name}_owned : guard_owned_range nut_guard_{name}_owner 1%num {count+1}%num nut_guard_{kind}_keys.\nProof. exact {owned_proof(tree,col)}. Qed.\n')
out += [f'Lemma nut_guard_all_decl_owned : guard_owned_range nut_guard_decl_owner 0%num {count+1}%num (nut_guard_port_ids ++ nut_guard_declared_keys).\nProof. exact(guard_owned_join nut_guard_decl_owner 0%num 1%num {count+1}%num nut_guard_port_ids nut_guard_declared_keys Logic.eq_refl Logic.eq_refl nut_guard_port_owned nut_guard_decl_owned). Qed.\n',
 'Lemma nut_guard_declared_unique : fast_uniq (map FC.port_id lo_module_0_ports ++ flatten(map FC.declared lo_module_0_stmts)) = true.\nProof. rewrite nut_guard_port_ids_correct nut_guard_declared_keys_correct. apply guard_nodup_fast_unique. exact(proj1 nut_guard_all_decl_owned). Qed.\n',
 'Lemma nut_guard_drivers_unique : fast_uniq (flatten(map FC.drivers lo_module_0_stmts)) = true.\nProof. rewrite nut_guard_drivers_keys_correct. apply guard_nodup_fast_unique. exact(proj1 nut_guard_driver_owned). Qed.\n',
 'Lemma nut_guard_ports_explicit : all (fun port => FC.explicit (FC.port_type port)) lo_module_0_ports = true.\nProof. vm_compute. reflexivity. Qed.\n',
 'Lemma nut_guard_zero_sample_valid : FC.valid_sample lo_module_0_ports (FC.zero_sample lo_module_0_ports) = true.\nProof. vm_compute. reflexivity. Qed.\n',
 f'Definition nut_guard_output_ids : seq VarOrder.T := {seq(outputs)}.\nLemma nut_guard_output_ids_correct : map FC.port_id (filter (fun p => ~~ FC.is_input p) lo_module_0_ports) = nut_guard_output_ids.\nProof. vm_compute. reflexivity. Qed.\n']
# Static output membership uses a checked tree path and at most one 128-item leaf.
def find_path(t,leaf):
 if isinstance(t,int):return [] if t==leaf else None
 for side,sub in enumerate(t):
  tail=find_path(sub,leaf)
  if tail is not None:return [side]+tail
 return None
for n,key in enumerate(outputs):
 leaf=next(i for i,ks in enumerate(chunks) if key in ks[2]);path=find_path(tree,leaf)
 out.append(f'Lemma nut_guard_output_member_{n} : List.In ({key}%num) nut_guard_pending_keys.\nProof. unfold nut_guard_pending_keys.\n')
 for side in path:out.append(' apply List.in_or_app. '+('right.\n' if side else 'left.\n'))
 out.append(' apply FN.mem_to_list_in. vm_compute. reflexivity. Qed.\n')
out +=['Lemma nut_guard_outputs_in_pending : List.incl nut_guard_output_ids nut_guard_pending_keys.\nProof. move=> key Member. cbn [nut_guard_output_ids] in Member.\n']
for n in range(len(outputs)):
 out.append(f' destruct Member as [Equal|Member]; [subst key; exact nut_guard_output_member_{n}|].\n')
out += [' contradiction. Qed.\n',
 'Lemma nut_guard_outputs_potentially_ready : FC.all_known (map FC.port_id(filter (fun p => ~~ FC.is_input p) lo_module_0_ports)) (nut_initial_known ++ flatten(map FC.drivers (FC.pending lo_module_0_stmts))) = true.\nProof. rewrite nut_guard_output_ids_correct nut_guard_pending_keys_correct. apply guard_all_known_from_inclusion. exact(guard_inclusion_append_right _ _ _ nut_guard_outputs_in_pending). Qed.\n']
for name in ['ports_explicit','supported','declared_unique','drivers_unique','zero_sample_valid','outputs_potentially_ready']:
 out.append(f'Print Assumptions nut_guard_{name}.\n')
(root/'proof/NutCoreStaticGuards.v').write_text(''.join(out))
(root/'reports/static-guards-inventory.json').write_text(json.dumps(dict(model_sha256=hashlib.sha256(text.encode()).hexdigest(),chunks=count,statements=len(rows),ports=len(portids),declared_keys=len(decl_owner)-len(portids),driver_keys=len(driver_owner),owner_runs=len(runs),pending_keys=sum(len(x[2]) for x in chunks),outputs=len(outputs),status='Diagnostic; every extracted key/tag/support claim and aggregate is rechecked in Coq.'),indent=2)+'\n')
print(json.dumps(dict(chunks=count,owner_runs=len(runs),generated_bytes=sum(len(x) for x in out))))
