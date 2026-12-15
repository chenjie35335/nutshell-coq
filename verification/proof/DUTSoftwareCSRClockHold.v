From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel NutCoreStatic DUTSoftwareCSRBindings DUTSoftwareCSRHold DUTSoftwareCSRTypes RFInitializationBase ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module DUTSoftwareCSRClockHold.










Lemma initial_known k delay:NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.target k delay \in NutCoreStatic.nut_initial_known.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma pending_frame k delay:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.target k delay))NutCoreStatic.nut_pending.
Proof.
 apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=>Member.
 exact(NutCoreStatic.nut_pending_targets_disjoint_initial_known(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.target k delay)Member(firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (initial_known k delay))).
Qed.
Lemma driver_free k delay:firrtl.LoFormalExpr.LoFormalExpr.invalid_free(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.driver k delay)=true.
Proof. destruct k,delay;reflexivity. Qed.
Theorem first_zero choices reset_inputs initial phase inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states) k delay:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 Store.acc(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.target k delay)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=>Init.
 have[state[Root[_ Next]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs initial lo_module_0_ports lo_module_0_stmts(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.target k delay)64 41545%num(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.decl_prefix k delay)(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.decl_suffix k delay)Logic.eq_refl(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.decl_split k delay)(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.decl_after k delay)(pending_frame k delay)Init.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.target k delay)64 41545%num(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.decl_prefix k delay)(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.decl_suffix k delay)state Root(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.decl_split k delay)(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.decl_after k delay)(pending_frame k delay).
 by rewrite Carry Next.
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma next_value k delay:
 Store.acc(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.target k delay)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(firrtl.LoCircuit.LoCircuit.value(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.driver k delay)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
Proof.
 have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.target k delay)64 41545%num(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.decl_prefix k delay)(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.decl_suffix k delay)(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.drive_prefix k delay)(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.drive_suffix k delay)(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.driver k delay)(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.decl_split k delay)(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.drive_split k delay)(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.is_reg k delay)(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.decl_before k delay)(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.decl_after k delay)(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.drive_after k delay).
 rewrite(firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.driver k delay)choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.target k delay))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(driver_free k delay))in Value.
 injection Value as Word. by rewrite -Word in Next.
Qed.
Theorem next_live k:
 Store.acc(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.reg k)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 41544%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.update k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))else zeros 64.
Proof.
 have T:TE.vtyp(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.update k)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by apply NutProof.DUTSoftwareCSRTypes.DUTSoftwareCSRTypes.field_type;destruct k;cbn[NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.update NutProof.DUTSoftwareCSRTypes.DUTSoftwareCSRTypes.fields List.In];tauto.
 rewrite(next_value k false)/NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.driver NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux.
 cbn[LoFirrtl.type_of_fexpr]. rewrite T !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 destruct k;cbn[NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.reset_width Nat.max Nat.sub];rewrite !zext0;
 case:(is_zero(Store.acc 41544%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
Theorem next_delay k:
 Store.acc(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.target k true)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.reg k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. rewrite(next_value k true). reflexivity. Qed.
Theorem zero_step k:
 (is_zero(Store.acc 43804%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true) ->
 Store.acc(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.reg k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 Store.acc(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.reg k)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 64 /\
 Store.acc(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.target k true)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 64.
Proof.
 move=>Nonwrite Zero. split.
 - rewrite(next_live k)(NutProof.DUTSoftwareCSRHold.DUTSoftwareCSRHold.update_hold view k Nonwrite)Zero NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
   case:(is_zero(Store.acc 41544%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
 - by rewrite(next_delay k)Zero.
Qed.
End Actual.
Theorem adjacent_zero choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)k:
 (is_zero(Store.acc 43804%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true) ->
 Store.acc(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.reg k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=zeros 64 ->
 Store.acc(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.reg k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=zeros 64 /\Store.acc(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.target k true)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=zeros 64.
Proof.
 move=>Nonwrite Zero. have[Live Delay]:=zero_step before k Nonwrite Zero.
 have LiveCarry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.target k false)64 41545%num(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.decl_prefix k false)(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.decl_suffix k false)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.decl_split k false)(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.decl_after k false)(pending_frame k false).
 have DelayCarry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.target k true)64 41545%num(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.decl_prefix k true)(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.decl_suffix k true)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.decl_split k true)(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.decl_after k true)(pending_frame k true).
 split;[by rewrite LiveCarry Live|by rewrite DelayCarry Delay].
Qed.
Print Assumptions adjacent_zero.
End DUTSoftwareCSRClockHold.
