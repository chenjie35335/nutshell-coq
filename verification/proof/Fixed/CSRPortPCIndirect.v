From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import ForwardNodes RFPortJointBits CSRPortPCSourceWidth.
Module CSRPortPCIndirect.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone ForwardNodes.ForwardNodes.
Lemma m70328:check_node dictionary lo_module_0_stmt_32621. Proof. vm_compute;reflexivity. Qed.
Lemma m70327:check_node dictionary lo_module_0_stmt_32622. Proof. vm_compute;reflexivity. Qed.
Lemma m70326:check_node dictionary lo_module_0_stmt_32623. Proof. vm_compute;reflexivity. Qed.
Lemma m70325:check_node dictionary lo_module_0_stmt_32624. Proof. vm_compute;reflexivity. Qed.
Lemma m65117:check_node dictionary lo_module_0_stmt_32625. Proof. vm_compute;reflexivity. Qed.
Lemma m56236:check_node dictionary lo_module_0_stmt_48167. Proof. vm_compute;reflexivity. Qed.
Lemma m56235:check_node dictionary lo_module_0_stmt_48168. Proof. vm_compute;reflexivity. Qed.
Lemma m56224:check_node dictionary lo_module_0_stmt_48169. Proof. vm_compute;reflexivity. Qed.
Lemma m56249:check_node dictionary lo_module_0_stmt_48156. Proof. vm_compute;reflexivity. Qed.
Lemma m56248:check_node dictionary lo_module_0_stmt_48157. Proof. vm_compute;reflexivity. Qed.
Lemma m56240:check_node dictionary lo_module_0_stmt_48158. Proof. vm_compute;reflexivity. Qed.
Definition align a:=C.fit (Fuint 64) (false::extract 63 1 a).
Definition base x:=C.fit (Fuint 64) (Store.acc 30773%num x).
Definition target x:=C.fit (Fuint 64) (LoFirrtl.addB_ext (base x) (Store.acc 52564%num x)).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Local Notation wt:=(CSRPortPCSourceWidth.CSRPortPCSourceWidth.widths snap).
Lemma source70328:Store.acc 70328%num s=base s.
Proof.
 have [T70328 V70328]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m70328)) Logic.eq_refl.
 rewrite value_ref in V70328. cbn [LoFirrtl.type_of_fexpr] in V70328.
 by rewrite (wt 30773%num 64 ltac:(vm_compute;reflexivity)) in V70328.
Qed.
Lemma source56236:Store.acc 56236%num s=base s.
Proof.
 have [T56236 V56236]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m56236)) Logic.eq_refl.
 rewrite value_ref in V56236. cbn [LoFirrtl.type_of_fexpr] in V56236.
 by rewrite (wt 30773%num 64 ltac:(vm_compute;reflexivity)) in V56236.
Qed.
Lemma source56249:Store.acc 56249%num s=base s.
Proof.
 have [T56249 V56249]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m56249)) Logic.eq_refl.
 rewrite value_ref in V56249. cbn [LoFirrtl.type_of_fexpr] in V56249.
 by rewrite (wt 30773%num 64 ltac:(vm_compute;reflexivity)) in V56249.
Qed.
Lemma sum:Store.acc 70326%num s=target s.
Proof.
 have [T70328 V70328]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m70328)) Logic.eq_refl.
 have [T70327 V70327]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m70327)) Logic.eq_refl.
 have [T70326 V70326]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m70326)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T70328. rewrite (wt 30773%num 64 ltac:(vm_compute;reflexivity)) in T70328.
 rewrite LoExpressionFacts.value_binary !value_ref in V70327.
 have Width:=wt 52564%num 64 ltac:(vm_compute;reflexivity).
 cbn [LoFirrtl.type_of_fexpr] in T70327,V70327.
 rewrite T70328 Width in T70327,V70327.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref in V70326.
 cbn [LoFirrtl.type_of_fexpr] in V70326. rewrite T70327 in V70326.
 rewrite V70326 V70327 source70328 /target. cbn -[C.fit zext low extract LoFirrtl.addB_ext].
 by rewrite ?zext0 ?MemoryDataRequest.MemoryDataRequest.tail65 ?fit_idempotent.
Qed.
Theorem selected65117:Store.acc 65117%num s=align (target s).
Proof.
 have [T [E W]]:=RFJointBits.raw snap 70325%num 70326%num 63 1 m70325.
 have [T65117 V65117]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m65117)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V65117.
 cbn [LoFirrtl.type_of_fexpr] in V65117. rewrite T in V65117.
 change (Store.acc 65117%num s=C.fit (Fuint 64) (false::Store.acc 70325%num s)) in V65117.
 by rewrite V65117 E sum.
Qed.
Print Assumptions selected65117.
Theorem selected56224:Store.acc 56224%num s=align (base s).
Proof.
 have [T [E W]]:=RFJointBits.raw snap 56235%num 56236%num 63 1 m56235.
 have [T56224 V56224]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m56224)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V56224.
 cbn [LoFirrtl.type_of_fexpr] in V56224. rewrite T in V56224.
 change (Store.acc 56224%num s=C.fit (Fuint 64) (false::Store.acc 56235%num s)) in V56224.
 by rewrite V56224 E source56236.
Qed.
Print Assumptions selected56224.
Theorem selected56240:Store.acc 56240%num s=align (base s).
Proof.
 have [T [E W]]:=RFJointBits.raw snap 56248%num 56249%num 63 1 m56248.
 have [T56240 V56240]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m56240)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V56240.
 cbn [LoFirrtl.type_of_fexpr] in V56240. rewrite T in V56240.
 change (Store.acc 56240%num s=C.fit (Fuint 64) (false::Store.acc 56248%num s)) in V56240.
 by rewrite V56240 E source56249.
Qed.
Print Assumptions selected56240.
End Snap.
End CSRPortPCIndirect.
