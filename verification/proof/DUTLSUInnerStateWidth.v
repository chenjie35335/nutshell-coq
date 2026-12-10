From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTLSUInnerStateFrame ParameterizedRFTransitionCone.
Module DUTLSUInnerStateWidth.
Module B:=DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Definition lane:=B.InnerState.
Lemma next_width_two {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 size(Store.acc 45243%num(C.next_registers(V.view_state view)))= 2.
Proof.
 have [word [Value Next]]:=L.lane_driver_value view 45243%num 2 44961%num
 (B.decl_prefix lane)(B.decl_suffix lane)(B.drive_prefix lane)(B.drive_suffix lane)(B.drive_body lane)
 (B.decl_split lane)(B.drive_split lane)(B.reg_member lane)(B.decl_before lane)(B.decl_after lane)(B.drive_after lane).
 rewrite Next ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity.
Qed.
Theorem current_width_two choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1) :
 size(Store.acc 45243%num(L.lane_store after))= 2.
Proof.
 rewrite (DUTLSUInnerStateFrame.DUTLSUInnerStateFrame.current_carry choices p0 p1 older i0 s0 i1 s1 before after lane).
 exact(next_width_two before).
Qed.
Print Assumptions next_width_two.
Print Assumptions current_width_two.
End DUTLSUInnerStateWidth.
