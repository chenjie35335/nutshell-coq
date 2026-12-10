From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CSRProofSupportMscratchProfile CSRProofSupportMscratchHistoryWrite CSRProofSupportMscratchRMW CSRProofSupportMscratchPureReadSimulation CSRProofSupportMscratchRegisterCommit CSRProofSupportMscratchSimulation MscratchWriteHold MscratchWDataMath CSRReadOnlyReferenceDecode.
Module CSRProofSupportMscratchProfileStep.
Lemma actual_pure_read choices k states tokens origin events previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states) op :
 MscratchJointEffectHistory.MscratchJointEffectHistory.history choices k states tokens origin events ->
 is_zero(Store.acc 41544%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 List.In op CSRProofSupportMscratchPureReadSimulation.CSRProofSupportMscratchPureReadSimulation.operations ->
 Store.acc 41539%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 op ->
 CSRProofSupportMscratchPureReadSimulation.CSRProofSupportMscratchPureReadSimulation.zero_operand op (ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 41899%num (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 41899%num (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros History Reset Class Operation Zero.
 case Active:(is_zero(Store.acc 43834%num (ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - exact (MscratchWriteHold.MscratchWriteHold.hold view Reset Active).
 - rewrite (CSRProofSupportMscratchHistoryWrite.CSRProofSupportMscratchHistoryWrite.actual_write choices k states tokens origin events previous inputs view History Reset Active).
   unfold CSRProofSupportMscratchPureReadSimulation.CSRProofSupportMscratchPureReadSimulation.operations in Class.
   destruct Class as [E|[E|[E|[E|False]]]];try contradiction;subst op;
   cbn [CSRProofSupportMscratchPureReadSimulation.CSRProofSupportMscratchPureReadSimulation.zero_operand] in Zero.
   + exact (CSRProofSupportMscratchRMW.CSRProofSupportMscratchRMW.dut_csrrs_zero_data view Active Operation Zero).
   + exact (CSRProofSupportMscratchRMW.CSRProofSupportMscratchRMW.dut_csrrc_zero_data view Active Operation Zero).
   + exact (CSRProofSupportMscratchRMW.CSRProofSupportMscratchRMW.dut_csrrsi_zero_data view Active Operation Zero).
   + exact (CSRProofSupportMscratchRMW.CSRProofSupportMscratchRMW.dut_csrrci_zero_data view Active Operation Zero).
Qed.
Theorem paired_event_update choices k states tokens origin events previous inputs reference_phase reference_previous reference_inputs reference_states
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices reference_phase reference_previous reference_inputs reference_states) :
 MscratchJointEffectHistory.MscratchJointEffectHistory.history choices k states tokens origin events ->
 is_zero(Store.acc 41544%num (ActualRegisterLane.ActualRegisterLane.lane_store dut))=true ->
 is_zero(Store.acc 8902%num (ActualRegisterLane.ActualRegisterLane.lane_store reference))=true ->
 CSRProofSupportMscratchProfile.CSRProofSupportMscratchProfile.paired_event
 (ActualRegisterLane.ActualRegisterLane.lane_store dut) (ActualRegisterLane.ActualRegisterLane.lane_store reference) ->
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 41899%num (ActualRegisterLane.ActualRegisterLane.lane_store dut))=
 Store.acc 14660%num (ActualRegisterLane.ActualRegisterLane.lane_store reference) ->
 Store.acc 41899%num (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state dut))=
 Store.acc 9683%num (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state reference)).
Proof.
 intros History DutReset ReferenceReset Event OldIH.
 destruct Event as [Hold|[Normal|PureRead]].
 - destruct Hold as [Inactive Selected].
   rewrite (MscratchWriteHold.MscratchWriteHold.hold dut DutReset Inactive)
   CSRProofSupportMscratchRegisterCommit.CSRProofSupportMscratchRegisterCommit.actual_reference_next ReferenceReset.
   rewrite ReferenceMscratchBranches.ReferenceMscratchBranches.actual_next Selected -OldIH
   ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
 - destruct Normal as [op Support]. have [Class [Active Rest]]:=Support.
   have Old:CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.old_relation op
   (ActualRegisterLane.ActualRegisterLane.lane_store dut) (ActualRegisterLane.ActualRegisterLane.lane_store reference).
   { unfold CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.operations in Class.
     destruct Class as [E|[E|[E|[E|[E|[E|False]]]]]];try contradiction;subst op;
     cbn [CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.old_relation];first [exact I|exact OldIH]. }
   have Data:=CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.actual_cross_edge_write_data dut reference op Support Old.
   rewrite (CSRProofSupportMscratchHistoryWrite.CSRProofSupportMscratchHistoryWrite.actual_write choices k states tokens origin events previous inputs dut History DutReset Active)
   CSRProofSupportMscratchRegisterCommit.CSRProofSupportMscratchRegisterCommit.actual_reference_next ReferenceReset -Data.
   symmetry. exact (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ (MscratchWDataMath.MscratchWDataMath.width_43706 dut)).
 - destruct PureRead as [op [Class [Operation [Zero [Index Pattern]]]]].
   have DutNext:=actual_pure_read choices k states tokens origin events previous inputs dut op History DutReset Class Operation Zero.
   have ReferenceNext:=CSRReadOnlyReferenceDecode.CSRReadOnlyReferenceDecode.actual_rmw_zero_index_holds reference op Class Pattern Index.
   rewrite DutNext CSRProofSupportMscratchRegisterCommit.CSRProofSupportMscratchRegisterCommit.actual_reference_next ReferenceReset ReferenceNext -OldIH
   ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Print Assumptions paired_event_update.
End CSRProofSupportMscratchProfileStep.
