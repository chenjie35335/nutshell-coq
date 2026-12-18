From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import ForwardNodes RFPortJointBits RFPortJointFlushLine CSRPortFrontendRoute CSRPortPCFlush.
From NutFixed Require Import CSRPortPCQueuePorts CSRPortPCFIFO.
From NutFixed Require Import CSRPortPCIBFPorts.
Module CSRPortPCIBFForecast.
Import CSRRead ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIBFPorts.CSRPortPCIBFPorts.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary S.base.
Definition inc x n:=L.addB_ext x (if n==2 then [::false;true] else [::false;false;true]).
Definition normal s n:=opt s 86878%num (Store.acc 81779%num s)
 (opt s 86792%num (inc (Store.acc n s) 2) (inc (Store.acc n s) 4)).
Definition guess s:=opt s 86813%num (normal s 81781%num)
 (opt s 86831%num (normal s 86767%num) (opt s 86846%num (inc (Store.acc 86756%num s) 4)
 (opt s 86854%num (Store.acc 86754%num s) (zeros 39)))).
Section Edge.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma add2 x y z:
 hit x (bin Badd (ref y) (num 2 [::false;true])) ->
 hit z (@Eprim_unop VarOrder.T (Utail 1) (ref x)) ->
 TE.vtyp y te=Fuint 39 -> field te s z (inc (Store.acc y s) 2).
Proof.
 move=> A B Y. have [TA Add]:=read snap _ _ A Logic.eq_refl.
 unfold bin,num,ref in Add,TA.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in Add.
 cbn [L.type_of_fexpr] in TA,Add. rewrite Y in TA Add.
 have [TT Tail]:=read snap _ _ B Logic.eq_refl. unfold ref in TT,Tail.
 cbn [L.type_of_fexpr] in TT,Tail. rewrite TA in TT Tail.
 have Width:size (Store.acc x s)=40 by rewrite Add fit_uint_low size_low.
 change (Store.acc z s=C.fit (Fuint 39) (low (size (Store.acc x s)-1) (Store.acc x s))) in Tail.
 split;first exact TT.
 rewrite Tail Width Add /put !fit_uint_low !(low_low _ (leqnn 39)) (low_low _ (erefl true:39<=40)).
 reflexivity.
Qed.
Lemma add4 x y z:
 hit x (bin Badd (ref y) (num 3 [::false;false;true])) ->
 hit z (@Eprim_unop VarOrder.T (Utail 1) (ref x)) ->
 TE.vtyp y te=Fuint 39 -> field te s z (inc (Store.acc y s) 4).
Proof.
 move=> A B Y. have [TA Add]:=read snap _ _ A Logic.eq_refl.
 unfold bin,num,ref in Add,TA.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in Add.
 cbn [L.type_of_fexpr] in TA,Add. rewrite Y in TA Add.
 have [TT Tail]:=read snap _ _ B Logic.eq_refl. unfold ref in TT,Tail.
 cbn [L.type_of_fexpr] in TT,Tail. rewrite TA in TT Tail.
 have Width:size (Store.acc x s)=40 by rewrite Add fit_uint_low size_low.
 change (Store.acc z s=C.fit (Fuint 39) (low (size (Store.acc x s)-1) (Store.acc x s))) in Tail.
 split;first exact TT.
 rewrite Tail Width Add /put !fit_uint_low !(low_low _ (leqnn 39)) (low_low _ (erefl true:39<=40)).
 reflexivity.
Qed.
Theorem predicted:clear s=false ->field te s 86766%num (guess s).
Proof.
 move=> Clean.
 have Y:=wire snap _ _ t81781.
 have P:=wire snap _ _ t81779.
 have D:=proj1 (current snap Clean).
 have A:=add2 86915%num 81781%num 86913%num m86915 m86913 Y.
 have B:=add4 86914%num 81781%num 86912%num m86914 m86912 Y.
 have J:=select snap 86911%num 86792%num 86913%num 86912%num _ _ m86911 A B.
 have Idle:=select_wire snap 86825%num 86878%num 81779%num 86911%num _ m86825 P J.
 have A1:=add2 86884%num 86767%num 86882%num m86884 m86882 D.
 have B1:=add4 86883%num 86767%num 86881%num m86883 m86881 D.
 have K:=select snap 86880%num 86792%num 86882%num 86881%num _ _ m86880 A1 B1.
 have Extra:=select_wire snap 86840%num 86878%num 81779%num 86880%num _ m86840 P K.
 have Wait:=add4 86857%num 86756%num 86852%num m86857 m86852 (wire snap _ _ t86756).
 have Jump:=zero_arm snap 86851%num 86754%num m86851 (wire snap _ _ t86754).
 have W:=select snap 86839%num 86846%num 86852%num 86851%num _ _ m86839 Wait Jump.
 have X:=select snap 86824%num 86831%num 86840%num 86839%num _ _ m86824 Extra W.
 have Z:=select snap 86808%num 86813%num 86825%num 86824%num _ _ m86808 Idle X.
 exact (valid snap 86799%num 86808%num 86766%num _ Clean m86799 m86766 Z).
Qed.
End Edge.
Print Assumptions predicted.
End CSRPortPCIBFForecast.
