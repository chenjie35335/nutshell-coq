From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreSegmentSetup NutCoreSegmentInitial NutCoreSegmentStart KnownStoreWidths.
Module NutCoreInitialKnownWidths.


(* Checks the existing normalized initial store/types snapshot. It does not
   run initialize_regs or settle again, nor assert widths for unknown wires. *)
Definition initial_width_check :=
 let store := nut_seg_store_value in let types := nut_seg_types_value in
 all (fun id => size (Store.acc id store) == sizeof_fgtyp (TE.vtyp id types)) nut_seg_start_known.
Lemma initial_width_certificate : initial_width_check = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque nut_seg_store_value nut_seg_types_value nut_seg_start_known.
Theorem actual_initial_known_typed : NutProof.KnownStoreWidths.KnownStoreWidths.typed_known nut_seg_types_value nut_seg_start_known nut_seg_store_value.
Proof.
 intros id Member.
 have Width := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_width_certificate Member.
 exact (elimT eqP Width).
Qed.
Print Assumptions actual_initial_known_typed.
End NutCoreInitialKnownWidths.
