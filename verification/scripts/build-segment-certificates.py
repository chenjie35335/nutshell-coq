#!/usr/bin/env python3
"""Generate head-only tag certificates and a lazy balanced statement selector."""
import pathlib,re,hashlib
root=pathlib.Path(__file__).resolve().parents[2]; src=root/'verification/proof/NutCoreModel.v'; text=src.read_text()
statements={int(n):body for n,body in re.findall(r'^Definition lo_module_0_stmt_(\d+) :[^\n]* := (.*)\.$',text,re.M)}
chunks={int(n):[int(i) for i in re.findall(r'lo_module_0_stmt_(\d+)',body)] for n,body in re.findall(r'^Definition lo_module_0_stmts_chunk_(\d+) :[^\n]* := (.*)\.$',text,re.M)}
expr=re.search(r'^Definition lo_module_0_stmts :[^\n]* := (.*)\.$',text,re.M).group(1)
tokens=re.findall(r'lo_module_0_stmts_chunk_\d+|\+\+|[()]',expr);pos=0
def atom():
 global pos
 t=tokens[pos];pos+=1
 if t=='(':
  out=tree();assert tokens[pos]==')';pos+=1;return out
 return 'SCLeaf '+t.rsplit('_',1)[1]
def tree():
 global pos
 a=atom()
 if pos<len(tokens) and tokens[pos]=='++':
  pos+=1;return '(SCJoin ('+a+') ('+tree()+'))'
 return a
tr=tree();assert pos==len(tokens)
def choose(a,b):
 if b-a==1:return f'lo_module_0_stmt_{a}'
 m=(a+b)//2
 return f'(if N.ltb key {m}%num then {choose(a,m)} else {choose(m,b)})'
def ls(ids):return '[::'+';'.join(f'lo_module_0_stmt_{i}' for i in ids)+']'
def nums(ids):return '[::'+';'.join(f'{i}%num' for i in ids)+']'
headers='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel FastLoEvaluation FastLoSegments.
'''
out=[headers,f'(* Source NutCoreModel SHA256 {hashlib.sha256(src.read_bytes()).hexdigest()} *)\n']
out += ['Inductive segment_chunk_tree := SCLeaf (n:nat) | SCJoin (a b:segment_chunk_tree).\n', 'Fixpoint segment_denote (table:nat->seq FC.stmt) tree := match tree with SCLeaf n=>table n | SCJoin a b=>segment_denote table a ++ segment_denote table b end.\n', 'Lemma segment_denote_ext table other tree : (forall n,table n=other n) -> segment_denote table tree=segment_denote other tree.\nProof. intro Same. elim:tree=>[n|a IH b JH] /=; [exact(Same n)|rewrite IH JH;reflexivity]. Qed.\n', 'Lemma segment_filter_denote pred table tree : filter pred (segment_denote table tree)=segment_denote (fun n=>filter pred(table n)) tree.\nProof. elim:tree=>[n|a IH b JH] /=;[reflexivity|rewrite filter_cat IH JH;reflexivity]. Qed.\n']
out += [f'Definition segment_source_tree := {tr}.\n']
out += ['Definition segment_source_table n : seq FC.stmt := match n with\n']+[f'| {n} => lo_module_0_stmts_chunk_{n}\n' for n in chunks]+['| _=>[::] end.\n','Lemma segment_source_denote : segment_denote segment_source_table segment_source_tree=lo_module_0_stmts.\nProof. reflexivity. Qed.\n']
out += [f'Definition nut_segment_code (key:VarOrder.T) : FC.stmt := if N.ltb key {len(statements)}%num then {choose(0,len(statements))} else @Sskip VarOrder.T.\n']
for kind,keep,predicate in [('register',lambda b:b.startswith('(@Sreg '),'register_statement'),('declaration',lambda b:not b.startswith(('(@Snode ','(@Sfcnct ')),'declaration_statement')]:
 for n,ids in chunks.items():
  selected=[i for i in ids if keep(statements[i])]
  out += [f'Definition segment_{kind}_chunk_{n} : seq FC.stmt := {ls(selected)}.\n',f'Lemma segment_{kind}_cert_{n} : filter {predicate} lo_module_0_stmts_chunk_{n} = segment_{kind}_chunk_{n}.\n',f'Proof. cbn [filter {predicate} lo_module_0_stmts_chunk_{n} '+ ' '.join(f'lo_module_0_stmt_{i}' for i in ids)+']. reflexivity. Qed.\n']
 out += [f'Definition segment_{kind}_table n : seq FC.stmt := match n with\n']+[f'| {n} => segment_{kind}_chunk_{n}\n' for n in chunks]+['| _=>[::] end.\n']
 out += [f'Lemma segment_{kind}_table_correct n : filter {predicate} (segment_source_table n)=segment_{kind}_table n.\nProof.\n']
 for n in chunks:out += [f'destruct n as[|n]; [exact segment_{kind}_cert_{n}|].\n']
 out += ['reflexivity. Qed.\n',f'Definition nut_segment_{kind}s := segment_denote segment_{kind}_table segment_source_tree.\n',f'Theorem nut_segment_{kind}s_correct : filter {predicate} lo_module_0_stmts=nut_segment_{kind}s.\nProof. rewrite -segment_source_denote segment_filter_denote. apply segment_denote_ext. exact segment_{kind}_table_correct. Qed.\n']
p=root/'verification/proof/NutCoreSegmentCertificates.v';p.write_text(''.join(out));print(p,len(statements),len(chunks),len(''.join(out)))
# The selector is checked against each original 128-statement chunk. No AST
# evaluator is used: kernel conversion follows the chosen decision-tree branch.
co=[headers.replace('FastLoSegments.','FastLoSegments FastKeyCertificates NutCoreSegmentCertificates.')] 
co+=['Fixpoint segment_ids_denote (table:nat->seq VarOrder.T) tree := match tree with SCLeaf n=>table n | SCJoin a b=>segment_ids_denote table a ++ segment_ids_denote table b end.\n','Lemma segment_ids_map code table tree : map code (segment_ids_denote table tree)=segment_denote (fun n=>map code(table n)) tree.\nProof. elim:tree=>[n|a IH b JH] /=;[reflexivity|rewrite map_cat IH JH;reflexivity]. Qed.\n']
for n,ids in chunks.items():
 co += [f'Definition segment_ids_chunk_{n} : seq VarOrder.T := {nums(ids)}.\n',f'Lemma segment_code_cert_{n} : map nut_segment_code segment_ids_chunk_{n}=lo_module_0_stmts_chunk_{n}.\nProof. reflexivity. Qed.\n']
co += ['Definition segment_ids_table n : seq VarOrder.T := match n with\n']+[f'| {n}=>segment_ids_chunk_{n}\n' for n in chunks]+['| _=>[::] end.\n','Lemma segment_code_table_correct n : map nut_segment_code(segment_ids_table n)=segment_source_table n.\nProof.\n']
for n in chunks:co += [f'destruct n as[|n];[exact segment_code_cert_{n}|].\n']
co += ['reflexivity. Qed.\n','Definition nut_segment_all_ids := segment_ids_denote segment_ids_table segment_source_tree.\n','Theorem nut_segment_code_correct : map nut_segment_code nut_segment_all_ids=lo_module_0_stmts.\nProof. rewrite /nut_segment_all_ids segment_ids_map -segment_source_denote. apply segment_denote_ext. exact segment_code_table_correct. Qed.\n']
regids=[int(re.search(r'@mk_freg VarOrder.T \((\d+)%num\)',b).group(1)) for b in statements.values() if b.startswith('(@Sreg ')]
co += [f'Definition nut_segment_register_ids : seq VarOrder.T := {nums(regids)}.\n','Lemma nut_segment_register_ids_correct : FC.reg_ids nut_segment_registers=nut_segment_register_ids.\nProof. vm_compute. reflexivity. Qed.\n','Definition nut_segment_register_keys := key_set nut_segment_register_ids.\n','Lemma nut_segment_register_keys_correct : nut_segment_register_keys=key_set nut_segment_register_ids.\nProof. reflexivity. Qed.\n']
(root/'verification/proof/NutCoreSegmentCode.v').write_text(''.join(co))
# An optimized pending list with a separately reified raw set (not bst proofs).
regset=set(regids)
def pending(i):
 b=statements[i]
 if b.startswith(('(@Sskip ','(@Swire ','(@Sreg ')):return False
 if b.startswith(('(@Sfcnct ','(@Sinvalid ')):
  sink=int(re.search(r'VarOrder.T \((\d+)%num\)',b).group(1));return sink not in regset
 return True
pd=[headers.replace('FastLoSegments.','FastLoSegments FastKeyCertificates SetCheckpoints NutCoreSegmentCertificates NutCoreSegmentCode.')]
pd += ['Fixpoint segment_select (mask:seq bool) (ss:seq FC.stmt) := match mask,ss with b::bt,s::st=>if b then s::segment_select bt st else segment_select bt st | _,_=>[::] end.\n','Lemma segment_filter_mask pred ss : filter pred ss=segment_select (map pred ss) ss.\nProof. elim:ss=>[|s ss IH];first reflexivity. simpl. rewrite IH. case:(pred s);reflexivity. Qed.\n','Definition segment_register_key_data := Eval vm_compute in VS.MSet.this (key_set nut_segment_register_ids).\n','Lemma segment_register_key_data_correct : VS.MSet.this(key_set nut_segment_register_ids)=segment_register_key_data.\nProof. vm_compute. reflexivity. Qed.\n','Definition segment_register_key_set := set_repack (key_set nut_segment_register_ids) segment_register_key_data segment_register_key_data_correct.\n','Lemma segment_register_key_set_correct : segment_register_key_set=key_set nut_segment_register_ids.\nProof. exact(set_repack_equal _ _ _). Qed.\n','Definition segment_pending_keep (st:FC.stmt) := match st with Sskip|Swire _ _|Sreg _=>false | Sfcnct v _|Sinvalid v=> ~~VS.mem v segment_register_key_set | _=>true end.\n','Lemma segment_actual_register_ids : FC.reg_ids lo_module_0_stmts=nut_segment_register_ids.\nProof. rewrite -(register_ids_filter lo_module_0_stmts) nut_segment_registers_correct. exact nut_segment_register_ids_correct. Qed.\n','Lemma segment_pending_filter : FC.pending lo_module_0_stmts=filter segment_pending_keep lo_module_0_stmts.\nProof. unfold FC.pending. apply eq_filter. intros st. destruct st; try reflexivity; unfold segment_pending_keep; rewrite segment_register_key_set_correct FastLoEvaluation.fast_key_set_mem segment_actual_register_ids; reflexivity. Qed.\n']
for n,ids in chunks.items():
 selected=[i for i in ids if pending(i)]
 pd += [f'Definition segment_pending_chunk_{n} : seq FC.stmt := {ls(selected)}.\n',f'Definition segment_pending_ids_chunk_{n} : seq VarOrder.T := {nums(selected)}.\n',f'Lemma segment_pending_mask_cert_{n} : map segment_pending_keep lo_module_0_stmts_chunk_{n}=[::'+ ';'.join('true' if pending(i) else 'false' for i in ids)+'].\nProof. vm_compute. reflexivity. Qed.\n'+f'Lemma segment_pending_tag_cert_{n} : filter segment_pending_keep lo_module_0_stmts_chunk_{n}=segment_pending_chunk_{n}.\nProof. rewrite segment_filter_mask segment_pending_mask_cert_{n}. reflexivity. Qed.\n',f'Lemma segment_pending_code_cert_{n} : map nut_segment_code segment_pending_ids_chunk_{n}=segment_pending_chunk_{n}.\nProof. reflexivity. Qed.\n']
for kind in ['pending','pending_ids']:
 typ='FC.stmt' if kind=='pending'else'VarOrder.T'
 pd += [f'Definition segment_{kind}_table n : seq {typ} := match n with\n']+[f'| {n}=>segment_{kind}_chunk_{n}\n' for n in chunks]+['| _=>[::] end.\n']
pd += ['Lemma segment_pending_tag_table n : filter segment_pending_keep(segment_source_table n)=segment_pending_table n.\nProof.\n']
for n in chunks:pd += [f'destruct n as[|n];[exact segment_pending_tag_cert_{n}|].\n']
pd += ['reflexivity. Qed.\n','Lemma segment_pending_code_table n : map nut_segment_code(segment_pending_ids_table n)=segment_pending_table n.\nProof.\n']
for n in chunks:pd += [f'destruct n as[|n];[exact segment_pending_code_cert_{n}|].\n']
pd += ['reflexivity. Qed.\n','Definition nut_segment_pending_ids := segment_ids_denote segment_pending_ids_table segment_source_tree.\n','Theorem nut_segment_pending_code_correct : map nut_segment_code nut_segment_pending_ids=FC.pending lo_module_0_stmts.\nProof. rewrite segment_pending_filter -segment_source_denote segment_filter_denote /nut_segment_pending_ids segment_ids_map. transitivity(segment_denote segment_pending_table segment_source_tree); apply segment_denote_ext; [exact segment_pending_code_table|intro n;symmetry;exact(segment_pending_tag_table n)]. Qed.\n']
(root/'verification/proof/NutCoreSegmentPending.v').write_text(''.join(pd))
