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
From NutFixed Require Import EventPortVector EventPortReferenceVector CSRPortData.
From NutProof Require Import DecoderMaskSemantics.
From NutFixed Require Import CSRPortDecode CSRPortTrapLogic ActualEdgeSnapshot EventPortSources TLBExecution.
From NutFixed Require Import CSRPortTrapPulse RFPortJointWBChoice RFPortJointWBEnable
 RFPortJointHazardFault.
From NutFixed Require Import RFPortJointWBResolution CSRPortIdleWiring.
Module RFJointTrapDrop.
Import CSRPortIdleWiring.CSRPortIdleWiring.
Import CSRPortTrapPulse.CSRPortTrapPulse.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 EventPortVector.EventPortVector EventPortReferenceVector.EventPortReferenceVector
 DecoderMaskSemantics.DecoderMaskSemantics CSRPortData.CSRPortData.
Import CSRPortDecode.CSRPortDecode CSRPortTrapLogic.CSRPortTrapLogic.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma suppressed {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let x:=C.current_values st in
 active x 75994%num=true -> active x 77895%num=true -> irq x=false ->
 Store.acc 8367%num x=from_nat 3 3 ->
 RFJointWBEnable.allowed x=false.
Proof.
 move=> x Live On NoIRQ Unit.
 rewrite (pulse snap) Live NoIRQ andbT orbF in On.
 have [T0 V0]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _
   (CSRPortTrapPulse.CSRPortTrapPulse.member lo_module_0_stmt_20807 ltac:(by left))) Logic.eq_refl.
 change (Store.acc 76936%num x=C.fit (Fuint 1) [::sync x]) in V0.
 have Flush: ~~ is_zero (Store.acc 8409%num x) && is_zero (Store.acc 8351%num x)=true.
 { rewrite (n75994 snap) (n75993 snap) (n76497 snap) /active negbK in Live. exact Live. }
 by rewrite /RFJointWBEnable.allowed /RFJointWBEnable.qualifies Flush Unit
   (path_value snap _ _ _ _ RFJointWBEnable.p76485) V0 On.
Qed.
Import ActualFlatEdgeView ActualRegisterLane.
Theorem control {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2) past :
 let x:=lane_store v in let y:=lane_store u in
 alignment x y -> Store.acc 75994%num x=[::true] ->
 is_zero (Store.acc 11610%num y)=false ->
 active y 19315%num=true -> Store.acc 8367%num x=from_nat 3 3 ->
 RFJointWBResolution.dropped x past.
Proof.
 move=> x y Al EX Live Trap Unit.
 have Valid:active x 75994%num=true by rewrite /active EX.
 have On:=CSRPortTrapPulse.CSRPortTrapPulse.transfer v w u Al.
 change (active x 77895%num=(active y 11610%num && active y 19315%num)) in On.
 rewrite Trap andbT /active Live in On.
 have H:=suppressed (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) Valid On (proj1 (proj2 Al Valid)) Unit.
 change (RFJointWBEnable.allowed x=false) in H.
 left. by rewrite /RFJointWBResolution.silent H orbT.
Qed.
Print Assumptions control.
End RFJointTrapDrop.
