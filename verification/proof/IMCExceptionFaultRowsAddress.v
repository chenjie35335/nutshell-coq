From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceMemoryAlignmentExact.
From NutProof Require IMCExceptionFaultRows.

Module IMCExceptionFaultRowsAddress.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.

(* For this GPR proof the effective address matters only for the loads.
   SH, SW and SD need no alignment assumption to exclude a register write. *)
Definition address_condition i (s:Store.t) : Prop :=
 match i with
 | LH  => is_zero (extract 0 0 (Store.acc 38405%num s)) = false
 | LW  => is_zero (extract 1 0 (Store.acc 38596%num s)) = false
 | LHU => is_zero (extract 0 0 (Store.acc 38964%num s)) = false
 | LWU => is_zero (extract 1 0 (Store.acc 39155%num s)) = false
 | LD  => is_zero (extract 2 0 (Store.acc 39346%num s)) = false
 | _ => True
 end.

Lemma inactive_bit b : b = false <-> is_zero [::b] = true.
Proof. destruct b; split; intro H; try discriminate H; reflexivity. Qed.

Section Edge.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).

Lemma load_failed_from_address i :
 address_condition i (lane_store view) <-> load_failed i (lane_store view).
Proof.
 destruct i; cbn [load_failed load_alignment address_condition]; try exact (iff_refl True).
 - have Flag : Store.acc 32143%num (lane_store view) =
     [::is_zero (extract 0 0 (Store.acc 38405%num (lane_store view)))] :=
     ReferenceMemoryAlignmentExact.ReferenceMemoryAlignmentExact.exact_32143 view.
   rewrite Flag. apply inactive_bit.
 - have Flag : Store.acc 31784%num (lane_store view) =
     [::is_zero (extract 1 0 (Store.acc 38596%num (lane_store view)))] :=
     ReferenceMemoryAlignmentExact.ReferenceMemoryAlignmentExact.exact_31784 view.
   rewrite Flag. apply inactive_bit.
 - have Flag : Store.acc 31123%num (lane_store view) =
     [::is_zero (extract 0 0 (Store.acc 38964%num (lane_store view)))] :=
     ReferenceMemoryAlignmentExact.ReferenceMemoryAlignmentExact.exact_31123 view.
   rewrite Flag. apply inactive_bit.
 - have Flag : Store.acc 28806%num (lane_store view) =
     [::is_zero (extract 1 0 (Store.acc 39155%num (lane_store view)))] :=
     ReferenceMemoryAlignmentExact.ReferenceMemoryAlignmentExact.exact_28806 view.
   rewrite Flag. apply inactive_bit.
 - have Flag : Store.acc 28449%num (lane_store view) =
     [::is_zero (extract 2 0 (Store.acc 39346%num (lane_store view)))] :=
     ReferenceMemoryAlignmentExact.ReferenceMemoryAlignmentExact.exact_28449 view.
   rewrite Flag. apply inactive_bit.
Qed.

Theorem inactive_from_address i :
 is_zero (Store.acc (key i) (lane_store view)) = false ->
 address_condition i (lane_store view) ->
 forall config, List.Forall (fun r=>row_active config (lane_store view) r=false)
   ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows.
Proof.
 move=> Active Address.
 exact (fault_inactive view i Active (proj1 (load_failed_from_address i) Address)).
Qed.
End Edge.
Print Assumptions load_failed_from_address.
Print Assumptions inactive_from_address.
End IMCExceptionFaultRowsAddress.
