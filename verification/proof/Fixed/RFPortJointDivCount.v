From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutFixed Require Import CheckerRows CheckerWiring ForwardNodes DUTAdd64Cone.
From NutProof Require Import ValueFlowCertificates LoExpressionFacts.
From NutFixed Require Import RFPortJointNoAGates.
From NutFixed Require Import RFPortJointEntry.
From NutFixed Require Import RFPortJointMulInput RFPortJointMulArm RFPortJointMulFun
 RFPortJointMulReady RFPortJointMulStart RFPortJointMulActive RFPortJointMulAccept RFPortJointMulSelect RFPortJointMulEX.
Module RFJointDivCount.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Definition total (cnt:bits):=Z.of_nat (to_nat cnt).
Definition count s:=total (Store.acc 79712%num s).
Definition step (cnt:bits):=low 6 (LoFirrtl.ebinop_op Badd (Fuint 6) (Fuint 1) cnt [::true]).
Definition term (cnt:bits):=cnt == from_nat 6 63.
Definition correct (cnt:bits):=
 (total cnt <=? 63)%Z &&
 (term cnt == (total cnt =? 63)%Z) &&
 ((term cnt) || (total (step cnt) =? total cnt + 1)%Z).
Lemma verified:all correct (words 6).
Proof. vm_compute;reflexivity. Qed.
Lemma limits cnt: size cnt = 6 ->
 (0<=total cnt<=63)%Z /\ (term cnt=true <-> total cnt=63%Z) /\
 (term cnt=false -> total (step cnt)=(total cnt+1)%Z).
Proof.
 move=> W. have /andP[/andP[L /eqP E] H]:=allP verified _ (listed _ _ W).
 split;first exact (conj (Nat2Z.is_nonneg _) ((proj1 (Z.leb_le _ _)) L)).
 split;first by rewrite E Z.eqb_eq.
 move=> Zero. rewrite Zero orFb in H. exact ((proj1 (Z.eqb_eq _ _)) H).
Qed.
Lemma inc:check_node dictionary lo_module_0_stmt_19011.
Proof. vm_compute; reflexivity. Qed.
Lemma lowpart:check_node dictionary lo_module_0_stmt_19012.
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Lemma value_unary op e store types:
 LoCircuit.LoCircuit.value(@Eprim_unop VarOrder.T op e)store types=
 LoFirrtl.eunop_op op(LoFirrtl.type_of_fexpr e types)(LoCircuit.LoCircuit.value e store types).
Proof.
 unfold LoCircuit.LoCircuit.value. cbn[LoFirrtl.eval_fexpr].
 destruct(LoExpressionFacts.expression_without_memory_preserves_register_store e Store.empty store types)as[word E].
 rewrite E. reflexivity.
Qed.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma t79712:check_wire S.table S.base 79712%num 6.
Proof. vm_compute; reflexivity. Qed.
Theorem value: Store.acc 79754%num s=step (Store.acc 79712%num s).
Proof.
 have [T1 A]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ inc)) Logic.eq_refl.
 have [_ B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ lowpart)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary T.value_ref T.value_literal in A.
 cbn [LoFirrtl.type_of_fexpr] in A,T1. rewrite (wire snap _ _ t79712) in A,T1.
 rewrite value_unary T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in B. rewrite T1 in B.
 change (Store.acc 79754%num s=C.fit (Fuint 6)
   (low (size (Store.acc 79758%num s)-1) (Store.acc 79758%num s))) in B.
 rewrite A !T.fit_uint_low size_low in B.
 have Bound:6<=7 by reflexivity.
 change (Store.acc 79754%num s=low 6 (low 6 (low 7 (LoFirrtl.ebinop_op Badd (Fuint 6) (Fuint 1)
 (Store.acc 79712%num s) [::true])))) in B.
 by rewrite (low_low _ (leqnn 6)) (low_low _ Bound) in B.
Qed.
End Run.
Print Assumptions value.
End RFJointDivCount.
