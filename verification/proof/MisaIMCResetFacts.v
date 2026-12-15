From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic.
From NutProof Require MisaRegisterBindings MisaRegisterStep MisaOldStateFeedback MscratchHistoryFrames MisaActualWrite MisaUpdateExpressions MisaInitialConstants MisaInitialNodeValues MisaInitialEdgeValues MisaReferenceInitialValue ReferenceMisaCSRRWICommit CSRResetBubbles MisaRegisterObservation ParameterizedRFTransitionCone.
Module MisaIMCResetFacts.






Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env nut_initial_known TE.vtyp.
Lemma dut_pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 41911%num)nut_pending.
Proof. exact(MscratchHistoryFrames.MscratchHistoryFrames.initial_known_pending_frame _ MisaRegisterBindings.MisaRegisterBindings.misa_dut_initial_known). Qed.
Lemma adjacent_dut choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 41911%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 41911%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)).
Proof.
 exact(ActualRegisterLane.ActualRegisterLane.lane_current_carry after 41911%num 64 41545%num MisaRegisterBindings.MisaRegisterBindings.misa_dut_decl_prefix MisaRegisterBindings.MisaRegisterBindings.misa_dut_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(ActualFlatEdgeView.ActualFlatEdgeView.view_root before)MisaRegisterBindings.MisaRegisterBindings.misa_dut_decl_split MisaRegisterBindings.MisaRegisterBindings.misa_dut_decl_after dut_pending_frame).
Qed.
Lemma actual_dut_initializer {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41986%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=MisaReferenceInitialValue.MisaReferenceInitialValue.initial.
Proof.
 have Init:=MisaInitialNodeValues.MisaInitialNodeValues.dut_initial_from_nodes choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (MisaInitialEdgeValues.MisaInitialEdgeValues.node_cone_on_edge view MisaInitialConstants.MisaInitialConstants.dut_cone MisaInitialEdgeValues.MisaInitialEdgeValues.dut_nodes MisaInitialEdgeValues.MisaInitialEdgeValues.dut_pending).
 rewrite MisaInitialConstants.MisaInitialConstants.initial_values_equal MisaReferenceInitialValue.MisaReferenceInitialValue.closed_initial in Init. exact Init.
Qed.
Theorem reset_next_common {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 41911%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=MisaReferenceInitialValue.MisaReferenceInitialValue.initial /\
 Store.acc 9697%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=MisaReferenceInitialValue.MisaReferenceInitialValue.initial.
Proof.
 move=>Reset.
 have TI:=MisaActualWrite.MisaActualWrite.actual_type64 view 41986%num ltac:(unfold MisaActualWriteBindings.MisaActualWriteBindings.targets64;left;reflexivity).
 have TW:=MisaActualWrite.MisaActualWrite.actual_type64 view 41985%num ltac:(unfold MisaActualWriteBindings.MisaActualWriteBindings.targets64;do 6 right;left;reflexivity).
 have Dut:=MisaRegisterStep.MisaRegisterStep.misa_dut_next view.
 change(Store.acc 41911%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.value MisaUpdateExpressions.MisaUpdateExpressions.reset_select(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)))in Dut.
 rewrite(MisaUpdateExpressions.MisaUpdateExpressions.reset_select_value _ _ TI TW)Reset(actual_dut_initializer view)in Dut.
 have Ref:=MisaRegisterStep.MisaRegisterStep.misa_reference_next view.
 change(Store.acc 9697%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.value MisaUpdateExpressions.MisaUpdateExpressions.reference_reset_select(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)))in Ref.
 rewrite(MisaUpdateExpressions.MisaUpdateExpressions.reference_reset_select_value _ _ (ReferenceMisaCSRRWICommit.ReferenceMisaCSRRWICommit.init_type view)(ReferenceMisaCSRRWICommit.ReferenceMisaCSRRWICommit.output_type view))(CSRResetBubbles.CSRResetBubbles.resets_equal view)Reset(MisaReferenceInitialValue.MisaReferenceInitialValue.actual_initial view)in Ref.
 split;[exact Dut|exact Ref].
Qed.
End MisaIMCResetFacts.
