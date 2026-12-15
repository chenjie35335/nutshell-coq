From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTLSUInnerStateFrame ParameterizedRFTransitionCone.
Module DUTLSUInnerStateWidth.




Definition lane:=NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.InnerState.
Lemma next_width_two {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 size(Store.acc 45243%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))= 2.
Proof.
 have [word [Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view 45243%num 2 44961%num
 (NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_prefix lane)(NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_suffix lane)(NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.drive_prefix lane)(NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.drive_suffix lane)(NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.drive_body lane)
 (NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_split lane)(NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.drive_split lane)(NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.reg_member lane)(NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_before lane)(NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_after lane)(NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.drive_after lane).
 rewrite Next ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity.
Qed.
Theorem current_width_two choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 size(Store.acc 45243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))= 2.
Proof.
 rewrite (DUTLSUInnerStateFrame.DUTLSUInnerStateFrame.current_carry choices p0 p1 older i0 s0 i1 s1 before after lane).
 exact(next_width_two before).
Qed.
Print Assumptions next_width_two.
Print Assumptions current_width_two.
End DUTLSUInnerStateWidth.
