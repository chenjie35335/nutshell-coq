From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRProofSupportMscratchRMW CSRProofSupportMscratchReferenceReadOnly CSRProofSupportMscratchRegisterCommit MscratchWriteHold MscratchMaskedData ParameterizedRFTransitionCone.
Module CSRProofSupportMscratchPureReadSimulation.
Definition operations:seq nat := [::2;3;6;7].
Definition zero_operand op (store:Store.t) : Prop :=
 match op with
 | 2|3=>Store.acc 41541%num store=zeros 64
 | 6|7=>extract 19 15 (Store.acc 41537%num store)=zeros 5
 | _=>False
 end.
Theorem actual_dut_pure_read_next {choices inputs result phase previous sample}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample (LoCircuit.LoCircuit.final_state result)) op :
 generated_lo_run choices inputs=Some result ->
 is_zero(Store.acc 41544%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 List.In op operations ->
 Store.acc 41539%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 op ->
 zero_operand op (ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 41899%num (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 41899%num (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Run Reset Class Operation Zero.
 case Active:(is_zero(Store.acc 43834%num (ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - exact (MscratchWriteHold.MscratchWriteHold.hold view Reset Active).
 - rewrite (MscratchMaskedData.MscratchMaskedData.write_from_run view Run Reset Active).
   unfold operations in Class. destruct Class as [E|[E|[E|[E|False]]]];try contradiction;subst op;cbn[zero_operand] in Zero.
   + exact (CSRProofSupportMscratchRMW.CSRProofSupportMscratchRMW.dut_csrrs_zero_data view Active Operation Zero).
   + exact (CSRProofSupportMscratchRMW.CSRProofSupportMscratchRMW.dut_csrrc_zero_data view Active Operation Zero).
   + exact (CSRProofSupportMscratchRMW.CSRProofSupportMscratchRMW.dut_csrrsi_zero_data view Active Operation Zero).
   + exact (CSRProofSupportMscratchRMW.CSRProofSupportMscratchRMW.dut_csrrci_zero_data view Active Operation Zero).
Qed.
Theorem actual_cross_edge_pure_read_next {choices inputs result dut_phase dut_previous dut_inputs reference_phase reference_previous reference_inputs reference_states}
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices dut_phase dut_previous dut_inputs (LoCircuit.LoCircuit.final_state result))
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices reference_phase reference_previous reference_inputs reference_states) op :
 generated_lo_run choices inputs=Some result ->
 is_zero(Store.acc 41544%num (ActualRegisterLane.ActualRegisterLane.lane_store dut))=true ->
 is_zero(Store.acc 8902%num (ActualRegisterLane.ActualRegisterLane.lane_store reference))=true ->
 List.In op operations ->
 Store.acc 41539%num (ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 7 op ->
 zero_operand op (ActualRegisterLane.ActualRegisterLane.lane_store dut) ->
 Store.acc 21679%num (ActualRegisterLane.ActualRegisterLane.lane_store reference)=zeros 5 ->
 is_zero(Store.acc 17133%num (ActualRegisterLane.ActualRegisterLane.lane_store reference))=true ->
 is_zero(Store.acc 19917%num (ActualRegisterLane.ActualRegisterLane.lane_store reference))=true ->
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 41899%num (ActualRegisterLane.ActualRegisterLane.lane_store dut))=
 Store.acc 14660%num (ActualRegisterLane.ActualRegisterLane.lane_store reference) ->
 Store.acc 41899%num (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state dut))=
 Store.acc 9683%num (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state reference)).
Proof.
 intros Run DutReset ReferenceReset Class Operation Zero Index OverwriteImmediate OverwriteRegister OldIH.
 rewrite (actual_dut_pure_read_next dut op Run DutReset Class Operation Zero).
 rewrite CSRProofSupportMscratchRegisterCommit.CSRProofSupportMscratchRegisterCommit.actual_reference_next ReferenceReset.
 rewrite (CSRProofSupportMscratchReferenceReadOnly.CSRProofSupportMscratchReferenceReadOnly.actual_zero_index_holds reference Index OverwriteImmediate OverwriteRegister).
 rewrite -OldIH ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Print Assumptions actual_dut_pure_read_next.
Print Assumptions actual_cross_edge_pure_read_next.
End CSRProofSupportMscratchPureReadSimulation.
