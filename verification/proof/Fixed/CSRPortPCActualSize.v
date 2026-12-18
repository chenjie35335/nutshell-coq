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
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUTagTypes CSRPortIFUCacheTypes IBF91Cone CSRPortPCFetchFrontier.
From NutFixed Require Import CSRPortIFUReadyTypes.
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFUBranchSteps CSRPortPCIBFForecast CSRPortPCIBFPorts.
From NutFixed Require Import CSRPortIFUBranchAdvance EventPortSignals EventPortDelay PCPortReference.
Module CSRPortPCActualSize.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m19533:check_node dictionary lo_module_0_stmt_85327.
Proof. vm_compute;reflexivity. Qed.
Lemma m19534:check_node dictionary lo_module_0_stmt_85326.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Lemma equal a:size a= 2 ->
 C.fit (Fuint 1) (LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 2) (Fuint 2) a [::true;true])=
 [::a==[::true;true]].
Proof. destruct a as [|a [|b [|c tl]]];try discriminate;by destruct a,b. Qed.
Lemma size_bit {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let s:=C.current_values st in
 is_zero (Store.acc 19533%num s)=(extract 1 0 (Store.acc 19145%num s)!=[::true;true]).
Proof.
 move=> s.
 have [T [A W]]:=RFJointBits.raw snap 19534%num 19145%num 1 0 m19534.
 have [_ E]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m19533)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in E. cbn [L.type_of_fexpr] in E.
 rewrite T A (equal _ W) in E. unfold s. rewrite E. by case:(_==_).
Qed.
Lemma truncate a:
 extract 1 0 (C.fit (Fuint 32) (extract 31 0 a))=extract 1 0 a.
Proof.
 rewrite -!(@low_as_extract 2 _ (Logic.eq_refl true)) -(@low_as_extract 32 _ (Logic.eq_refl true)).
 by rewrite fit_uint_low !(low_low _ (Logic.eq_refl true:2<=32)).
Qed.
Theorem actual {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1) (u:edge_view choices p2 s1 i2 s2):
 is_zero (Store.acc 11610%num (lane_store u))=false ->
 is_zero (Store.acc 75730%num (lane_store u))=false ->
 is_zero (Store.acc 19533%num (lane_store u))=CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.small (lane_store v).
Proof.
 move=> Live Normal. have Snap:=ActualEdgeSnapshot.snap u.
 have [Fire _]:=EventPortCommit.EventPortCommit.commit_capture v w u Live.
 have Transfer:=proj2 (EventPortDelay.EventPortDelay.instruction v w u Fire).
 have Word:=EventPortSignals.EventPortSignals.instruction Snap Live Normal.
 unfold lane_store in Transfer |- *. by rewrite (size_bit Snap) Word Transfer truncate.
Qed.
Print Assumptions actual.
End CSRPortPCActualSize.
