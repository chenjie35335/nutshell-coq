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
From NutProof Require DecoderMaskProjection.
From NutProof Require Import MscratchWriteOwnerZero.
Module RFJointEntry.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Lemma comm a b :
 C.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1) a b)=
 C.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1) (C.fit (Fuint 1) b) a).
Proof.
 rewrite !fit_uint_low. cbn [LoFirrtl.ebinop_op]. rewrite !zext0.
 rewrite !DecoderMaskProjection.DecoderMaskProjection.low_andB (low_low _ (leqnn 1)).
 case:a=>[|x a];case:b=>[|y b];rewrite ?low1_cons ?low_nil;try reflexivity.
 all: try by destruct x.
 all: try by destruct y.
 by destruct x,y.
Qed.
Lemma ready:chain S.table S.base regs 1 8353%num 8352%num [::94105].
Proof. vm_compute;reflexivity. Qed.
Lemma t8353:check_wire S.table S.base 8353%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t8352:check_wire S.table S.base 8352%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t8918:check_wire S.table S.base 8918%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t7680:check_wire S.table S.base 7680%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma m93363:check_node dictionary lo_module_0_stmt_93363.
Proof. vm_compute;reflexivity. Qed.
Lemma m93366:check_node dictionary lo_module_0_stmt_93366.
Proof. vm_compute;reflexivity. Qed.
Lemma m93367:check_node dictionary lo_module_0_stmt_93367.
Proof. vm_compute;reflexivity. Qed.
Lemma m93368:check_node dictionary lo_module_0_stmt_93368.
Proof. vm_compute;reflexivity. Qed.
Lemma m93369:check_node dictionary lo_module_0_stmt_93369.
Proof. vm_compute;reflexivity. Qed.
Lemma m93370:check_node dictionary lo_module_0_stmt_93370.
Proof. vm_compute;reflexivity. Qed.
Lemma m93487:check_node dictionary lo_module_0_stmt_93487.
Proof. vm_compute;reflexivity. Qed.

Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary.
Section Live.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma fire:Store.acc 8856%num s=Store.acc 8984%num s.
Proof.
 have [_ A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m93487)) Logic.eq_refl.
 have [_ B]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m93363)) Logic.eq_refl.

 rewrite LoExpressionFacts.value_binary !value_ref in A. rewrite LoExpressionFacts.value_binary !value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (wire snap _ _ t8352) (wire snap _ _ t8918) in A.
 rewrite (wire snap _ _ t8353) (wire snap _ _ t8918) in B.
 rewrite A B (path_value snap _ _ _ _ ready). exact (comm _ _).
Qed.
Lemma issue:Store.acc 8924%num s=Store.acc 8983%num s.
Proof.
 have [_ A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m93367)) Logic.eq_refl.
 have [_ B]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m93370)) Logic.eq_refl.

 by rewrite A B.
Qed.
Lemma stay: is_zero (Store.acc 8924%num s)=true ->
 is_zero (Store.acc 7679%num s)=false ->
 is_zero (Store.acc 8856%num s)=true /\ is_zero (Store.acc 7680%num s)=false.
Proof.
 move=> Empty. rewrite issue in Empty.
 have [TA A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m93366)) Logic.eq_refl.
 have [TB B]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m93368)) Logic.eq_refl.
 have [TC D]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m93369)) Logic.eq_refl.

 rewrite value_mux !value_ref value_literal in A. rewrite value_mux !value_ref value_literal in B. rewrite value_mux !value_ref value_literal in D.
 cbn [LoFirrtl.type_of_fexpr] in A,B,D,TA,TB,TC.
 rewrite (wire snap _ _ t7680) in A TA.
 change (TE.vtyp 8982%num te=Fuint 1) in TA.
 rewrite TA in B TB. change (TE.vtyp 8980%num te=Fuint 1) in TB.
 rewrite TB in D TC. rewrite Empty in B.
 rewrite D B A fire. case:(is_zero (Store.acc 8981%num s));last discriminate.
 case:(is_zero (Store.acc 8984%num s));last discriminate.
 move=> V. split;first reflexivity.
 change (is_zero (C.fit (Fuint 1) (zext 0 (C.fit (Fuint 1) (zext 0
    (C.fit (Fuint 1) (zext 0 (Store.acc 7680%num s)))))))=false) in V.
 rewrite !zext0 !fit_idempotent in V.
 case Z:(is_zero (Store.acc 7680%num s));last reflexivity. by rewrite (zero_fit _ _ Z) in V.
Qed.
End Live.
Print Assumptions stay.
End RFJointEntry.
