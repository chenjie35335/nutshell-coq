From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var.
From nbits Require Import NBits.
From NutProof Require Import ParameterizedRFTransitionCone.
Module DUTRFSharedMetadata.


(* These are compact candidate bindings.  DUTRFSharedASTCertificates checks
   their instantiated statements against the generated circuit.  x0 is
   deliberately excluded: its physical slot and architectural observation
   have different semantics. *)
Definition lane (index literal_width:nat) : NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.lane_parameters := {|
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register := N.of_nat (45966 - 3*index);
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_extract := (46083%num);
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_data_alias := (46082%num);
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_select := N.of_nat (46081-index);
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_gate := N.of_nat (45964-3*index);
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_zero := N.of_nat (45965-3*index);
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset := (8144%num);
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_enable := (8029%num);
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination := (8027%num);
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_data := (8025%num);
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index := index;
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal_width := literal_width;
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal := from_nat literal_width index
|}.
Definition lane_indices_and_widths : seq (nat*nat) := [::
 (1,1);(2,2);(3,2);(4,3);(5,3);(6,3);(7,3);
 (8,4);(9,4);(10,4);(11,4);(12,4);(13,4);(14,4);(15,4);
 (16,5);(17,5);(18,5);(19,5);(20,5);(21,5);(22,5);(23,5);
 (24,5);(25,5);(26,5);(27,5);(28,5);(29,5);(30,5);(31,5)].
Definition lanes := map (fun iw => lane iw.1 iw.2) lane_indices_and_widths.
Definition encoding_check p :=
 (size (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal p) == NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal_width p) &&
 (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal_width p <= 5) &&
 (zext (5 - NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal_width p) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal p) == from_nat 5 (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p)).
Lemma lanes_cover_nonzero_registers : map NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index lanes = iota 1 31.
Proof. vm_compute. reflexivity. Qed.
Lemma lane_registers_unique : uniq (map NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register lanes) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lane_encodings_checked : all encoding_check lanes = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lane_encoding p : List.In p lanes ->
 size (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal p) = NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal_width p /\
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal_width p <= 5 /\
 zext (5 - NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal_width p) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal p) = from_nat 5 (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p).
Proof.
 move=> Member.
 have Check := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ lane_encodings_checked Member.
 move/andP: Check => [/andP [/eqP Width Bound] /eqP Encoding].
 exact (conj Width (conj Bound Encoding)).
Qed.
Print Assumptions lanes_cover_nonzero_registers.
Print Assumptions lane_registers_unique.
Print Assumptions lane_encoding.
End DUTRFSharedMetadata.
