From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel NutCoreStatic DUTSoftwareCSRBindings DUTSoftwareCSRHold DUTSoftwareCSRTypes RFInitializationBase ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module DUTSoftwareCSRClockHold.
Module B:=DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.
Module T:=DUTSoftwareCSRTypes.DUTSoftwareCSRTypes.
Module H:=DUTSoftwareCSRHold.DUTSoftwareCSRHold.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module N:=LoFormalNodeEquations.LoFormalNodeEquations.
Lemma initial_known k delay:B.target k delay \in NutCoreStatic.nut_initial_known.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma pending_frame k delay:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets(B.target k delay))NutCoreStatic.nut_pending.
Proof.
 apply N.outside_targets_from_absent. move=>Member.
 exact(NutCoreStatic.nut_pending_targets_disjoint_initial_known(B.target k delay)Member(N.mem_to_list_in _ _ (initial_known k delay))).
Qed.
Lemma driver_free k delay:F.invalid_free(B.driver k delay)=true.
Proof. destruct k,delay;reflexivity. Qed.
Theorem first_zero choices reset_inputs initial phase inputs states
 (view:V.edge_view choices phase initial inputs states) k delay:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 Store.acc(B.target k delay)(A.lane_store view)=zeros 64.
Proof.
 move=>Init.
 have[state[Root[_ Next]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1[::lo_module_0]0%num[::][::]reset_inputs initial lo_module_0_ports lo_module_0_stmts(B.target k delay)64 41545%num(B.decl_prefix k delay)(B.decl_suffix k delay)Logic.eq_refl(B.decl_split k delay)(B.decl_after k delay)(pending_frame k delay)Init.
 have Carry:=A.lane_current_carry view(B.target k delay)64 41545%num(B.decl_prefix k delay)(B.decl_suffix k delay)state Root(B.decl_split k delay)(B.decl_after k delay)(pending_frame k delay).
 by rewrite Carry Next.
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma next_value k delay:
 Store.acc(B.target k delay)(C.next_registers(V.view_state view))=C.fit(Fuint 64)(C.value(B.driver k delay)(A.lane_store view)(V.view_types view)).
Proof.
 have[word[Value Next]]:=A.lane_driver_value view(B.target k delay)64 41545%num(B.decl_prefix k delay)(B.decl_suffix k delay)(B.drive_prefix k delay)(B.drive_suffix k delay)(B.driver k delay)(B.decl_split k delay)(B.drive_split k delay)(B.is_reg k delay)(B.decl_before k delay)(B.decl_after k delay)(B.drive_after k delay).
 rewrite(F.invalid_free_value(B.driver k delay)choices phase[::](F.ConnectionBody(B.target k delay))(A.lane_store view)(V.view_types view)(driver_free k delay))in Value.
 injection Value as Word. by rewrite -Word in Next.
Qed.
Theorem next_live k:
 Store.acc(B.reg k)(C.next_registers(V.view_state view))=
 if is_zero(Store.acc 41544%num(A.lane_store view))then C.fit(Fuint 64)(Store.acc(B.update k)(A.lane_store view))else zeros 64.
Proof.
 have T:TE.vtyp(B.update k)(V.view_types view)=Fuint 64 by apply T.field_type;destruct k;cbn[B.update T.fields List.In];tauto.
 rewrite(next_value k false)/B.driver P.value_mux.
 cbn[LoFirrtl.type_of_fexpr]. rewrite T !P.value_ref P.value_literal.
 destruct k;cbn[B.reset_width Nat.max Nat.sub];rewrite !zext0;
 case:(is_zero(Store.acc 41544%num(A.lane_store view)));reflexivity.
Qed.
Theorem next_delay k:
 Store.acc(B.target k true)(C.next_registers(V.view_state view))=C.fit(Fuint 64)(Store.acc(B.reg k)(A.lane_store view)).
Proof. rewrite(next_value k true). reflexivity. Qed.
Theorem zero_step k:
 (is_zero(Store.acc 43804%num(A.lane_store view))=true) ->
 Store.acc(B.reg k)(A.lane_store view)=zeros 64 ->
 Store.acc(B.reg k)(C.next_registers(V.view_state view))=zeros 64 /\
 Store.acc(B.target k true)(C.next_registers(V.view_state view))=zeros 64.
Proof.
 move=>Nonwrite Zero. split.
 - rewrite(next_live k)(H.update_hold view k Nonwrite)Zero P.fit_idempotent.
   case:(is_zero(Store.acc 41544%num(A.lane_store view)));reflexivity.
 - by rewrite(next_delay k)Zero.
Qed.
End Actual.
Theorem adjacent_zero choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1)k:
 (is_zero(Store.acc 43804%num(A.lane_store before))=true) ->
 Store.acc(B.reg k)(A.lane_store before)=zeros 64 ->
 Store.acc(B.reg k)(A.lane_store after)=zeros 64 /\Store.acc(B.target k true)(A.lane_store after)=zeros 64.
Proof.
 move=>Nonwrite Zero. have[Live Delay]:=zero_step before k Nonwrite Zero.
 have LiveCarry:=A.lane_current_carry after(B.target k false)64 41545%num(B.decl_prefix k false)(B.decl_suffix k false)(V.view_state before)(V.view_root before)(B.decl_split k false)(B.decl_after k false)(pending_frame k false).
 have DelayCarry:=A.lane_current_carry after(B.target k true)64 41545%num(B.decl_prefix k true)(B.decl_suffix k true)(V.view_state before)(V.view_root before)(B.decl_split k true)(B.decl_after k true)(pending_frame k true).
 split;[by rewrite LiveCarry Live|by rewrite DelayCarry Delay].
Qed.
Print Assumptions adjacent_zero.
End DUTSoftwareCSRClockHold.
