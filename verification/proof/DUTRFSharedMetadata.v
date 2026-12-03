From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var.
From nbits Require Import NBits.
From NutProof Require Import ParameterizedRFTransitionCone.
Module DUTRFSharedMetadata.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.

(* These are compact candidate bindings.  DUTRFSharedASTCertificates checks
   their instantiated statements against the generated circuit.  x0 is
   deliberately excluded: its physical slot and architectural observation
   have different semantics. *)
Definition lane (index literal_width:nat) : P.lane_parameters := {|
 P.rf_register := N.of_nat (45966 - 3*index);
 P.rf_extract := (46083%num);
 P.rf_data_alias := (46082%num);
 P.rf_select := N.of_nat (46081-index);
 P.rf_gate := N.of_nat (45964-3*index);
 P.rf_zero := N.of_nat (45965-3*index);
 P.rf_reset := (8144%num);
 P.rf_write_enable := (8029%num);
 P.rf_destination := (8027%num);
 P.rf_write_data := (8025%num);
 P.rf_index := index;
 P.rf_literal_width := literal_width;
 P.rf_literal := from_nat literal_width index
|}.
Definition lane_indices_and_widths : seq (nat*nat) := [::
 (1,1);(2,2);(3,2);(4,3);(5,3);(6,3);(7,3);
 (8,4);(9,4);(10,4);(11,4);(12,4);(13,4);(14,4);(15,4);
 (16,5);(17,5);(18,5);(19,5);(20,5);(21,5);(22,5);(23,5);
 (24,5);(25,5);(26,5);(27,5);(28,5);(29,5);(30,5);(31,5)].
Definition lanes := map (fun iw => lane iw.1 iw.2) lane_indices_and_widths.
Definition encoding_check p :=
 (size (P.rf_literal p) == P.rf_literal_width p) &&
 (P.rf_literal_width p <= 5) &&
 (zext (5 - P.rf_literal_width p) (P.rf_literal p) == from_nat 5 (P.rf_index p)).
Lemma lanes_cover_nonzero_registers : map P.rf_index lanes = iota 1 31.
Proof. vm_compute. reflexivity. Qed.
Lemma lane_registers_unique : uniq (map P.rf_register lanes) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lane_encodings_checked : all encoding_check lanes = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lane_encoding p : List.In p lanes ->
 size (P.rf_literal p) = P.rf_literal_width p /\
 P.rf_literal_width p <= 5 /\
 zext (5 - P.rf_literal_width p) (P.rf_literal p) = from_nat 5 (P.rf_index p).
Proof.
 move=> Member.
 have Check := P.N.all_list_member _ _ _ _ lane_encodings_checked Member.
 move/andP: Check => [/andP [/eqP Width Bound] /eqP Encoding].
 exact (conj Width (conj Bound Encoding)).
Qed.
Print Assumptions lanes_cover_nonzero_registers.
Print Assumptions lane_registers_unique.
Print Assumptions lane_encoding.
End DUTRFSharedMetadata.
