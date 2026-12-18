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
Module RFJointTrapFree.
Import CSRPortTrapPulse.CSRPortTrapPulse.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 EventPortVector.EventPortVector EventPortReferenceVector.EventPortReferenceVector
 DecoderMaskSemantics.DecoderMaskSemantics CSRPortData.CSRPortData.
Import CSRPortDecode.CSRPortDecode CSRPortTrapLogic.CSRPortTrapLogic.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma inhibited {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let x:=C.current_values st in
 active x 75994%num=true -> active x 77895%num=false -> RFJointWBChoice.free x.
Proof.
 move=> x Live Off. split.
 - move=> _. exact (RFJointHazardFault.finish snap Live Off).
 - move=> _. rewrite (pulse snap) Live andbT in Off.
   have Quiet:sync x=false by move:Off;case:(sync x).
   have [T0 V0]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20807 ltac:(by left))) Logic.eq_refl.
   change (Store.acc 76936%num x=C.fit (Fuint 1) [::sync x]) in V0.
   by rewrite (path_value snap _ _ _ _ RFJointWBEnable.p76485) V0 Quiet.
Qed.
Import ActualFlatEdgeView ActualRegisterLane.
Theorem permitted {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2) :
 let x:=lane_store v in let y:=lane_store u in
 alignment x y -> Store.acc 75994%num x=[::true] ->
 active y 19315%num=false -> RFJointWBChoice.free x.
Proof.
 move=> x y Al EX NoTrap.
 have Live:active x 75994%num=true by rewrite /active EX.
 have Off:=CSRPortTrapPulse.CSRPortTrapPulse.transfer v w u Al.
 change (active x 77895%num=(active y 11610%num && active y 19315%num)) in Off.
 rewrite NoTrap andbF in Off.
 exact (inhibited (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) Live Off).
Qed.
Print Assumptions permitted.
End RFJointTrapFree.
