From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts.
From NutProof Require NutCoreModel NutCoreStatic ActualFlatEdgeView ActualRegisterLane MisaRegisterBindings MisaRegisterStep MisaRegisterObservation MisaUpdateExpressions ReferenceMisaCSRRWICommit MscratchHistoryFrames ParameterizedRFTransitionCone LoExpressionFacts.
Module MisaOldStateFeedback.
Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env NutCoreStatic.nut_initial_known.
Lemma delay_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (41912%num)) NutCoreStatic.nut_pending.
Proof. exact (MscratchHistoryFrames.MscratchHistoryFrames.initial_known_pending_frame _ MisaRegisterBindings.MisaRegisterBindings.misa_delay_initial_known). Qed.
Lemma reference_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (9697%num)) NutCoreStatic.nut_pending.
Proof. exact (MscratchHistoryFrames.MscratchHistoryFrames.initial_known_pending_frame _ MisaRegisterBindings.MisaRegisterBindings.misa_reference_initial_known). Qed.
Lemma adjacent_delay choices p0 p1 older i0 s0 i1 s1
 (a:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (b:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 Store.acc (41912%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state b))=
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (41911%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state a))).
Proof.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry b (41912%num) 64 (41545%num)
 MisaRegisterBindings.MisaRegisterBindings.misa_delay_decl_prefix MisaRegisterBindings.MisaRegisterBindings.misa_delay_decl_suffix
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state a) (ActualFlatEdgeView.ActualFlatEdgeView.view_root a)
 MisaRegisterBindings.MisaRegisterBindings.misa_delay_decl_split MisaRegisterBindings.MisaRegisterBindings.misa_delay_decl_after delay_pending_frame.
 rewrite Carry (MisaRegisterStep.MisaRegisterStep.misa_delay_next a). reflexivity.
Qed.
Lemma adjacent_reference choices p0 p1 older i0 s0 i1 s1
 (a:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (b:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 Store.acc (9697%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state b))=
 Store.acc (9697%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state a)).
Proof.
 exact (ActualRegisterLane.ActualRegisterLane.lane_current_carry b (9697%num) 64 (8903%num)
 MisaRegisterBindings.MisaRegisterBindings.misa_reference_decl_prefix MisaRegisterBindings.MisaRegisterBindings.misa_reference_decl_suffix
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state a) (ActualFlatEdgeView.ActualFlatEdgeView.view_root a)
 MisaRegisterBindings.MisaRegisterBindings.misa_reference_decl_split MisaRegisterBindings.MisaRegisterBindings.misa_reference_decl_after reference_pending_frame).
Qed.
Lemma previous_predicate_match {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 size (Store.acc (41912%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=64 ->
 Store.acc (8704%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true] ->
 Store.acc (41912%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9848%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=>Width Previous.
 pose store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 pose types:=ActualFlatEdgeView.ActualFlatEdgeView.view_types view.
 have Dut:=MisaRegisterObservation.MisaRegisterObservation.delay_observed view Width.
 have Ref:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (9017%num) (9848%num) 64
 ltac:(apply MisaRegisterObservation.MisaRegisterObservation.misa_pending;cbn [MisaRegisterObservation.MisaRegisterObservation.misa_statements List.In];tauto)
 (MisaRegisterObservation.MisaRegisterObservation.wire_type view (9017%num) ltac:(cbn [MisaRegisterObservation.MisaRegisterObservation.misa_wires List.In];tauto)).
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8704%num) _
 ltac:(apply MisaRegisterObservation.MisaRegisterObservation.misa_pending;cbn [MisaRegisterObservation.MisaRegisterObservation.misa_statements List.In];tauto).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] types store (8704%num) _ Node Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite (MisaRegisterObservation.MisaRegisterObservation.wire_type view (8535%num) ltac:(cbn [MisaRegisterObservation.MisaRegisterObservation.misa_wires List.In];tauto))
 (MisaRegisterObservation.MisaRegisterObservation.wire_type view (9017%num) ltac:(cbn [MisaRegisterObservation.MisaRegisterObservation.misa_wires List.In];tauto))
 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Dut Ref in Value.
 have RefWidth:size (LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9848%num) store))=64.
 { by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp] in Value.
 rewrite Width RefWidth maxnn subnn !zext0 in Value.
 rewrite Value in Previous. move:Previous=>[=Match]. exact (elimT eqP Match).
Qed.
Theorem previous_check_old_register choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (a:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (b:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (c:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2) :
 Store.acc (8704%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state b))=[::true] ->
 Store.acc (9697%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state c))=
 if is_zero (Store.acc (8902%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state b)))
 then LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (41911%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state a)))
 else LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9849%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state b))).
Proof.
 move=>Previous.
 have Delay:=adjacent_delay choices p0 p1 older i0 s0 i1 s1 a b.
 have Width:size (Store.acc (41912%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state b)))=64.
 { by rewrite Delay ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 have Match:=previous_predicate_match b Width Previous. rewrite Delay in Match.
 rewrite (adjacent_reference choices p1 p2 s0 i1 s1 i2 s2 b c) (MisaRegisterStep.MisaRegisterStep.misa_reference_next b).
 unfold MisaRegisterBindings.MisaRegisterBindings.misa_reference_driver_body.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux.
 cbn [LoFirrtl.type_of_fexpr].
 rewrite (ReferenceMisaCSRRWICommit.ReferenceMisaCSRRWICommit.init_type b)
 (ReferenceMisaCSRRWICommit.ReferenceMisaCSRRWICommit.output_type b)
 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?maxnn ?subnn ?zext0.
 change (LoCircuit.LoCircuit.fit (Fuint 64)
  (if ~~ is_zero (Store.acc (8902%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state b)))
   then Store.acc (9849%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state b))
   else Store.acc (9848%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state b))) =
  if is_zero (Store.acc (8902%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state b)))
  then LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (41911%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state a)))
  else LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9849%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state b)))).
 destruct (is_zero (Store.acc (8902%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state b)))) eqn:Reset;
 cbn [negb]; [symmetry;exact Match|reflexivity].
Qed.
Print Assumptions previous_predicate_match.
Print Assumptions previous_check_old_register.
End MisaOldStateFeedback.
