From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require FetchSequentialPCStep FetchSequentialPCBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module FetchPCResetStallStep.






Theorem two_views choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 51583%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)
 (if is_zero(Store.acc 46594%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then Store.acc 51582%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)else zext 7(zeros 31++[::true])).
Proof.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after 51583%num 39 46595%num NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_decl_prefix NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_decl_split NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_decl_after NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_pending_frame.
 by rewrite Carry NutProof.FetchSequentialPCStep.FetchSequentialPCStep.actual_next.
Qed.
Theorem stalled choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 46594%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 is_zero(Store.acc 51626%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 low 39(Store.acc 51583%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=low 39(Store.acc 51583%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 move=>Reset NoUpdate.
 have Select:=NutProof.FetchSequentialPCStep.FetchSequentialPCStep.mux39 before 51582%num 51626%num 51576%num 51583%num
 ltac:(apply NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.control_equation_pending;cbn[NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.control_equation_statements List.In];tauto)
 ltac:(apply NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.field_type;cbn[NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.fields List.In];tauto)
 ltac:(apply NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.field_type;cbn[NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.fields List.In];tauto).
 by rewrite(two_views choices p0 p1 older i0 s0 i1 s1 before after)Reset Select NoUpdate NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(Logic.eq_refl true:39<=39)).
Qed.
End FetchPCResetStallStep.
