#!/usr/bin/env python3
"""Regenerate checked LSU canonical typing certificates from current model AST."""
from pathlib import Path
import json,re
root=Path(__file__).resolve().parents[1]
model=(root/'proof/NutCoreModel.v').read_text()
cert=json.loads((root/'reports/lsu-cone.json').read_text())
checker=cert['cone'][-7:];start=checker[0]['position'];end=checker[-1]['position'];pred=cert['predicate']
chunk=start//128
assert end//128==chunk
count=len(re.findall(r'^Definition lo_module_0_stmts_chunk_',model,re.M))
# Reuse previously established generic finite-list/type-frame proofs, never old concrete certificates.
old=(root/'proof/LSUTypeEnvironment.v').read_text()
header=old[:old.index('Definition lsu_type_cone')]
helpers=old[old.index('Inductive type_chunk_tree'):old.index('Definition lsu_type_chunk_table')]
iteration=old[old.index('Lemma complete_types_last_iteration'):old.index('Lemma lsu_type_complete_positive')]
frame=old[old.index('Module LR :='):]
frame=frame[:frame.index('Print Assumptions lsu_settle_type_frame.')]
def bal(xs, f):
 if len(xs)==1:return xs[0]
 k=len(xs)//2
 return f(bal(xs[:k],f),bal(xs[k:],f))
def cat(indices):return bal([f'lo_module_0_stmts_chunk_{i}' for i in indices],lambda a,b:f'({a} ++ {b})')
def tree(indices):return bal([f'(TypeChunk {i})' for i in indices],lambda a,b:f'(TypeJoin {a} {b})')
def seq(indices):return '[::'+';'.join(f'lo_module_0_stmt_{i}' for i in indices)+']'
# Parse exact generated balanced concatenation into its symbolic chunk tree.
expr=re.search(r'^Definition lo_module_0_stmts : .*? := (.*?)\.$',model,re.M)[1]
tokens=re.findall(r'lo_module_0_stmts_chunk_\d+|\+\+|[()]',expr);at=0
def parse():
 global at
 t=tokens[at];at+=1
 if t!='(':return f'(TypeChunk {t.rsplit("_",1)[1]})'
 a=parse();assert tokens[at]=='++';at+=1;b=parse();assert tokens[at]==')';at+=1
 return f'(TypeJoin {a} {b})'
original=parse();assert at==len(tokens)
out=header
out+=f'Definition lsu_type_cone : seq TC.stmt := {seq(range(start,end+1))}.\n'
out+=f'Definition lsu_type_cone_front : seq TC.stmt := {seq(range(chunk*128,start))}.\n'
out+=f'Definition lsu_type_cone_tail : seq TC.stmt := {seq(range(end+1,(chunk+1)*128))}.\n'
out+=f'Lemma lsu_type_chunk_{chunk}_split : lo_module_0_stmts_chunk_{chunk} = lsu_type_cone_front ++ lsu_type_cone ++ lsu_type_cone_tail.\nProof. reflexivity. Qed.\n'
out+='Local Opaque '+' '.join(f'lo_module_0_stmts_chunk_{i}' for i in range(count))+'.\n'
out+=f'Definition lsu_type_earlier_chunks := {cat(list(range(chunk)))}.\n'
out+=f'Definition lsu_type_later_chunks := {cat(list(range(chunk+1,count)))}.\n'
out+='Definition lsu_type_prefix := lsu_type_earlier_chunks ++ lsu_type_cone_front.\nDefinition lsu_type_suffix := lsu_type_cone_tail ++ lsu_type_later_chunks.\n'+helpers
out+='Definition lsu_type_chunk_table : seq (seq TC.stmt) := [::'+';'.join(f'lo_module_0_stmts_chunk_{i}' for i in range(count))+'].\n'
out+=f'Definition lsu_type_original_tree := {original}.\n'
out+=f'Definition lsu_type_split_tree := (TypeJoin {tree(list(range(chunk)))} (TypeJoin (TypeChunk {chunk}) {tree(list(range(chunk+1,count)))})).\n'
out+='''Lemma lsu_type_split_indices : type_chunk_indices lsu_type_original_tree = type_chunk_indices lsu_type_split_tree.
Proof. vm_compute. reflexivity. Qed.
Lemma lsu_type_original_denote : type_chunk_denote lsu_type_chunk_table lsu_type_original_tree = lo_module_0_stmts.
Proof. reflexivity. Qed.
Lemma lsu_type_split_denote : type_chunk_denote lsu_type_chunk_table lsu_type_split_tree =
 lsu_type_earlier_chunks ++ (lo_module_0_stmts_chunk_CHUNK ++ lsu_type_later_chunks).
Proof. reflexivity. Qed.
Lemma lsu_type_actual_chunk_split : lo_module_0_stmts = lsu_type_earlier_chunks ++ (lo_module_0_stmts_chunk_CHUNK ++ lsu_type_later_chunks).
Proof. rewrite <- lsu_type_original_denote, <- lsu_type_split_denote. apply type_chunk_same_indices. exact lsu_type_split_indices. Qed.
Lemma lsu_type_reassociate (a b c d e : seq TC.stmt) : a ++ ((b ++ c ++ d) ++ e) = (a ++ b) ++ c ++ (d ++ e).
Proof. by rewrite !catA. Qed.
Lemma lsu_type_actual_list_split : lo_module_0_stmts = lsu_type_prefix ++ lsu_type_cone ++ lsu_type_suffix.
Proof. rewrite lsu_type_actual_chunk_split lsu_type_chunk_CHUNK_split.
 unfold lsu_type_prefix,lsu_type_suffix. apply lsu_type_reassociate. Qed.
'''.replace('CHUNK',str(chunk))
out+='Local Transparent '+' '.join(f'lo_module_0_stmts_chunk_{i}' for i in range(count))+'.\n'
for i in range(chunk+1,count):
 out+=f'Lemma lsu_type_chunk_{i}_outside : all (type_node_outside ({pred}%num)) lo_module_0_stmts_chunk_{i} = true.\nProof. vm_compute. reflexivity. Qed.\n'
out+=f'Lemma lsu_type_tail_outside : all (type_node_outside ({pred}%num)) lsu_type_cone_tail = true.\nProof. vm_compute. reflexivity. Qed.\n'
out+=f'Lemma type_node_outside_cat {{ss1 ss2 : seq TC.stmt}} :\n all (type_node_outside ({pred}%num)) ss1 = true -> all (type_node_outside ({pred}%num)) ss2 = true -> all (type_node_outside ({pred}%num)) (ss1 ++ ss2) = true.\nProof. intros Left Right. rewrite all_cat Left Right. reflexivity. Qed.\n'
proof=bal([f'lsu_type_chunk_{i}_outside' for i in range(chunk+1,count)],lambda a,b:f'(type_node_outside_cat {a} {b})')
out+=f'Lemma lsu_type_later_chunks_outside : all (type_node_outside ({pred}%num)) lsu_type_later_chunks = true.\nProof. exact {proof}. Qed.\n'
out+=f'''Lemma lsu_type_suffix_outside : all (type_node_outside ({pred}%num)) lsu_type_suffix = true.
Proof. unfold lsu_type_suffix. rewrite all_cat lsu_type_tail_outside lsu_type_later_chunks_outside. reflexivity. Qed.
Lemma lsu_type_cone_predicate_type te : TE.vtyp ({pred}%num) (TV.node_types lsu_type_cone te) = Fuint 1.
Proof. unfold TV.node_types,lsu_type_cone.
 cbn [List.fold_left {' '.join('lo_module_0_stmt_'+str(i) for i in range(start,end+1))} TL.type_of_fexpr].
 rewrite !type_lookup_add. vm_compute. reflexivity. Qed.
Lemma lsu_type_one_pass te : TE.vtyp ({pred}%num) (TV.node_types lo_module_0_stmts te) = Fuint 1.
Proof.
 rewrite lsu_type_actual_list_split (node_types_append lsu_type_prefix (lsu_type_cone ++ lsu_type_suffix) te)
 (node_types_append lsu_type_cone lsu_type_suffix (TV.node_types lsu_type_prefix te)).
 rewrite (node_types_frame ({pred}%num) lsu_type_suffix lsu_type_suffix_outside). apply lsu_type_cone_predicate_type.
Qed.
Local Opaque lo_module_0_stmts.
'''+iteration
out+=f'''Lemma lsu_type_complete_positive n te : TE.vtyp ({pred}%num) (TV.complete_types n.+1 lo_module_0_stmts te) = Fuint 1.
Proof. rewrite (complete_types_last_iteration n lo_module_0_stmts te). exact (lsu_type_one_pass (TV.complete_types n lo_module_0_stmts te)). Qed.
Lemma lsu_type_cone_nonempty (prefix suffix : seq TC.stmt) : 0 < size (prefix ++ lsu_type_cone ++ suffix).
Proof. rewrite !size_cat.
 have Cone : size lsu_type_cone = 7%nat := Logic.eq_refl.
 rewrite Cone !addn_gt0 /= orbT. reflexivity. Qed.
Lemma lsu_type_stmts_nonempty : 0 < size lo_module_0_stmts.
Proof. rewrite lsu_type_actual_list_split. apply lsu_type_cone_nonempty. Qed.
Definition lsu_canonical_types := TV.complete_types (size lo_module_0_stmts) lo_module_0_stmts (TC.type_env lo_module_0_ports lo_module_0_stmts).
Theorem lsu_canonical_predicate_node_type : TE.vtyp ({pred}%num) lsu_canonical_types = Fuint 1.
Proof. unfold lsu_canonical_types. destruct (size lo_module_0_stmts) as [|n] eqn:Size.
 - pose proof lsu_type_stmts_nonempty as Nonempty. rewrite Size in Nonempty. discriminate Nonempty.
 - apply lsu_type_complete_positive.
Qed.
Theorem lsu_assert98_canonical_predicate_type : TL.type_of_fexpr lo_assert_98_predicate lsu_canonical_types = Fuint 1.
Proof. exact lsu_canonical_predicate_node_type. Qed.
Print Assumptions lsu_type_actual_list_split.
Print Assumptions lsu_canonical_predicate_node_type.
Print Assumptions lsu_assert98_canonical_predicate_type.
'''+frame+'\nPrint Assumptions lsu_settle_type_frame.\n'
(root/'proof/LSUTypeEnvironment.v').write_text(out)
