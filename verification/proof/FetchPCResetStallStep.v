From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require FetchSequentialPCStep FetchSequentialPCBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module FetchPCResetStallStep.
Module B:=FetchSequentialPCBindings.FetchSequentialPCBindings.
Module S:=FetchSequentialPCStep.FetchSequentialPCStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Theorem two_views choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 Store.acc 51583%num(A.lane_store after)=C.fit(Fuint 39)
 (if is_zero(Store.acc 46594%num(A.lane_store before))then Store.acc 51582%num(A.lane_store before)else zext 7(zeros 31++[::true])).
Proof.
 have Carry:=A.lane_current_carry after 51583%num 39 46595%num B.pc_decl_prefix B.pc_decl_suffix(V.view_state before)(V.view_root before)B.pc_decl_split B.pc_decl_after B.pc_pending_frame.
 by rewrite Carry S.actual_next.
Qed.
Theorem stalled choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 46594%num(A.lane_store before))=true ->
 is_zero(Store.acc 51626%num(A.lane_store before))=true ->
 low 39(Store.acc 51583%num(A.lane_store after))=low 39(Store.acc 51583%num(A.lane_store before)).
Proof.
 move=>Reset NoUpdate.
 have Select:=S.mux39 before 51582%num 51626%num 51576%num 51583%num
 ltac:(apply B.control_equation_pending;cbn[B.control_equation_statements List.In];tauto)
 ltac:(apply B.field_type;cbn[B.fields List.In];tauto)
 ltac:(apply B.field_type;cbn[B.fields List.In];tauto).
 by rewrite(two_views choices p0 p1 older i0 s0 i1 s1 before after)Reset Select NoUpdate P.fit_idempotent P.fit_uint_low(low_low _(Logic.eq_refl true:39<=39)).
Qed.
End FetchPCResetStallStep.
