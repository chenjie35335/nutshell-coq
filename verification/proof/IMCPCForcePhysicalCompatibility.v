From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFExtraPNPCCrossingCompatibility IBFIdleRetainedNoForcePCStep IBFExtraEffectiveOffset LoadSynchronizedReceiptExecution.
Module IMCPCForcePhysicalCompatibility.
Lemma idle_compatible{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 ->
 Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 2 ->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 extract 38 3(Store.acc 46564%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=extract 38 3(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 IBFExtraPNPCCrossingCompatibility.IBFExtraPNPCCrossingCompatibility.crossing_pc view=low 39(LoFirrtl.addB_ext(Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 4)).
Proof.
 move=>State Offset Mask Compatible.
 have PC:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46566%num 46565%num 39
 ltac:(apply(FetchQueueFields.FetchQueueFields.connection_pending 15598 46566%num 46565%num);cbn[FetchQueueFields.FetchQueueFields.connections List.In];tauto)
 ltac:(apply FetchQueueFields.FetchQueueFields.field_type;cbn[FetchQueueFields.FetchQueueFields.typed_fields List.In];tauto).
 have Width:size(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=39 by rewrite PC ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Normal:low 39(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store view) by rewrite -{1}Width low_size.
 have Parts:=IBFIdleRetainedNoForcePCStep.IBFIdleRetainedNoForcePCStep.packet_parts _ Width(IBFIdleRetainedNoForcePCStep.IBFIdleRetainedNoForcePCStep.idle_input_offset view State Offset).
 have Advance:=IBFExtraSamePacketPCAdvance.IBFExtraSamePacketPCAdvance.two_plus_four _ (size_extract 38 3(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 rewrite Parts in Advance.
 rewrite/IBFExtraPNPCCrossingCompatibility.IBFExtraPNPCCrossingCompatibility.crossing_pc Compatible(IBFHalfwordPCContract.IBFHalfwordPCContract.normal_first_pc view State Mask)Normal Advance.
 apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_cat size_from_nat size_extract.
Qed.
Theorem actual_compatible choices initial whole parent records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->
 (Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices parent))=from_nat 2 0 \/Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices parent))=from_nat 2 1) ->
 Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices parent))=from_nat 3 2 ->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices parent))=[::false] ->
 extract 38 3(Store.acc 46564%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices parent)))=extract 38 3(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices parent))) ->
 low 39(LoFirrtl.addB_ext(Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices parent)))(from_nat 3 4))=
 low 39(IBFExtraPNPCCrossingCompatibility.IBFExtraPNPCCrossingCompatibility.crossing_pc(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices parent)).
Proof.
 move=>Run State Offset Mask Compatible.
 have Same:IBFExtraPNPCCrossingCompatibility.IBFExtraPNPCCrossingCompatibility.crossing_pc(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices parent)=low 39(LoFirrtl.addB_ext(Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices parent)))(from_nat 3 4)).
 { destruct State as[Idle|Extra].
   - exact(idle_compatible(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices parent)Idle Offset Mask Compatible).
   - have OldOffset:=IBFExtraEffectiveOffset.IBFExtraEffectiveOffset.actual_offset choices initial whole parent records Run Extra Offset.
     exact(proj2(IBFExtraPNPCCrossingCompatibility.IBFExtraPNPCCrossingCompatibility.actual_iff(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices parent)Extra OldOffset Mask)Compatible). }
 rewrite Same(low_low _ (leqnn 39)). reflexivity.
Qed.
End IMCPCForcePhysicalCompatibility.
