From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRProofSupportMscratchBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone MscratchRegisterBindings MscratchHistoryFrames.
Module CSRProofSupportMscratchOldStateTransport.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env.
Lemma actual_reference_old {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 14660%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 9683%num (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have WireType:=CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.field_type view 9684%num (Fuint 64)
 ltac:(unfold CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.fields;right;left;reflexivity).
 have Wire:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 9684%num 9683%num 64
 (CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.pending lo_module_0_stmt_54650 ltac:(unfold CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.statements;do 8 right;left;reflexivity)) WireType.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14660%num _
 (CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.pending lo_module_0_stmt_44280 ltac:(unfold CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.statements;do 7 right;left;reflexivity)).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 14660%num _ Node Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Value. rewrite WireType in Value.
 change (Store.acc 14660%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 9684%num (ActualRegisterLane.ActualRegisterLane.lane_store view))) in Value.
 rewrite Value Wire ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
(* Paired next-state equality is the induction hypothesis, carried by the two
   real initialize/settle transitions, rather than a support-domain assumption. *)
Theorem previous_next_implies_current_old {choices dut_phase dut_previous dut_inputs dut_states reference_phase reference_previous reference_inputs reference_states}
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices dut_phase dut_previous dut_inputs dut_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices reference_phase reference_previous reference_inputs reference_states)
 dut_old reference_old :
 LoCircuit.LoCircuit.state_at [::] dut_previous=Some dut_old ->
 LoCircuit.LoCircuit.state_at [::] reference_previous=Some reference_old ->
 Store.acc 41899%num (LoCircuit.LoCircuit.next_registers dut_old)=
 Store.acc 9683%num (LoCircuit.LoCircuit.next_registers reference_old) ->
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 41899%num (ActualRegisterLane.ActualRegisterLane.lane_store dut))=
 Store.acc 14660%num (ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 intros DutRoot ReferenceRoot IH.
 have DutCarry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry dut 41899%num 64 41545%num
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_prefix MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_suffix dut_old DutRoot
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_split MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_after MscratchHistoryFrames.MscratchHistoryFrames.dut_pending_frame.
 have ReferenceCarry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry reference 9683%num 64 8903%num
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_prefix MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_suffix reference_old ReferenceRoot
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_split MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_after
 (MscratchHistoryFrames.MscratchHistoryFrames.initial_known_pending_frame 9683%num MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_initial_known).
 rewrite actual_reference_old DutCarry ReferenceCarry IH. reflexivity.
Qed.
Print Assumptions actual_reference_old.
Print Assumptions previous_next_implies_current_old.
End CSRProofSupportMscratchOldStateTransport.
