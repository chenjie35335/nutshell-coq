From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From NutProof Require Import DUTImmediatePayloadExpressions ImmediateExtensionSemantics.
Module DUTImmediatePayloadFormats.
(* RV64 payload formats. RVC LI also supplies shift payloads; only their low six bits are the shift amount. *)
Definition normal_i_payload (instruction:bits) := (extract 31 20 instruction).
Definition normal_i instruction := sext 52 (normal_i_payload instruction).
Lemma normal_i_value instruction : DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50211 instruction = normal_i instruction.
Proof.
 change (cat (normal_i_payload instruction) (if ~~is_zero (extract 0 0 (extract 11 11 (normal_i_payload instruction))) then nseq 52 true else nseq 52 false) = sext (64-12) (normal_i_payload instruction)).
 apply (ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 12).
 change (size (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50252 instruction) = 12).
 exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50252 instruction).
Qed.
Print Assumptions normal_i_value.
Definition normal_s_payload (instruction:bits) := (cat (extract 11 7 instruction) (extract 31 25 instruction)).
Definition normal_s instruction := sext 52 (normal_s_payload instruction).
Lemma normal_s_value instruction : DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50209 instruction = normal_s instruction.
Proof.
 change (cat (normal_s_payload instruction) (if ~~is_zero (extract 0 0 (extract 11 11 (normal_s_payload instruction))) then nseq 52 true else nseq 52 false) = sext (64-12) (normal_s_payload instruction)).
 apply (ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 12).
 change (size (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50246 instruction) = 12).
 exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50246 instruction).
Qed.
Print Assumptions normal_s_value.
Definition normal_sa_payload (instruction:bits) := (cat (extract 11 7 instruction) (extract 31 25 instruction)).
Definition normal_sa instruction := sext 52 (normal_sa_payload instruction).
Lemma normal_sa_value instruction : DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50207 instruction = normal_sa instruction.
Proof.
 change (cat (normal_sa_payload instruction) (if ~~is_zero (extract 0 0 (extract 11 11 (normal_sa_payload instruction))) then nseq 52 true else nseq 52 false) = sext (64-12) (normal_sa_payload instruction)).
 apply (ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 12).
 change (size (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50240 instruction) = 12).
 exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50240 instruction).
Qed.
Print Assumptions normal_sa_value.
Definition normal_b_payload (instruction:bits) := (cat (cat (nseq 1 false) (extract 11 8 instruction)) (cat (extract 30 25 instruction) (cat (extract 7 7 instruction) (extract 31 31 instruction)))).
Definition normal_b instruction := sext 51 (normal_b_payload instruction).
Lemma normal_b_value instruction : DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50205 instruction = normal_b instruction.
Proof.
 change (cat (normal_b_payload instruction) (if ~~is_zero (extract 0 0 (extract 12 12 (normal_b_payload instruction))) then nseq 51 true else nseq 51 false) = sext (64-13) (normal_b_payload instruction)).
 apply (ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 13).
 change (size (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50229 instruction) = 13).
 exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50229 instruction).
Qed.
Print Assumptions normal_b_value.
Definition normal_u_payload (instruction:bits) := (cat (nseq 12 false) (extract 31 12 instruction)).
Definition normal_u instruction := sext 32 (normal_u_payload instruction).
Lemma normal_u_value instruction : DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50203 instruction = normal_u instruction.
Proof.
 change (cat (normal_u_payload instruction) (if ~~is_zero (extract 0 0 (extract 31 31 (normal_u_payload instruction))) then nseq 32 true else nseq 32 false) = sext (64-32) (normal_u_payload instruction)).
 apply (ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 32).
 change (size (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50224 instruction) = 32).
 exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50224 instruction).
Qed.
Print Assumptions normal_u_value.
Definition normal_j_payload (instruction:bits) := (cat (cat (nseq 1 false) (extract 30 21 instruction)) (cat (extract 20 20 instruction) (cat (extract 19 12 instruction) (extract 31 31 instruction)))).
Definition normal_j instruction := sext 43 (normal_j_payload instruction).
Lemma normal_j_value instruction : DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50201 instruction = normal_j instruction.
Proof.
 change (cat (normal_j_payload instruction) (if ~~is_zero (extract 0 0 (extract 20 20 (normal_j_payload instruction))) then nseq 43 true else nseq 43 false) = sext (64-21) (normal_j_payload instruction)).
 apply (ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 21).
 change (size (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50213 instruction) = 21).
 exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50213 instruction).
Qed.
Print Assumptions normal_j_value.
Definition rvc_lwsp_payload (instruction:bits) := (cat (cat (nseq 2 false) (extract 6 4 instruction)) (cat (extract 12 12 instruction) (extract 3 2 instruction))).
Definition rvc_lwsp instruction := zext 56 (rvc_lwsp_payload instruction).
Lemma rvc_lwsp_value instruction : DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50075 instruction = rvc_lwsp instruction.
Proof.
 reflexivity.
Qed.
Print Assumptions rvc_lwsp_value.
Definition rvc_ldsp_payload (instruction:bits) := (cat (cat (nseq 3 false) (extract 6 5 instruction)) (cat (extract 12 12 instruction) (extract 4 2 instruction))).
Definition rvc_ldsp instruction := zext 55 (rvc_ldsp_payload instruction).
Lemma rvc_ldsp_value instruction : DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50073 instruction = rvc_ldsp instruction.
Proof.
 reflexivity.
Qed.
Print Assumptions rvc_ldsp_value.
Definition rvc_swsp_payload (instruction:bits) := (cat (nseq 2 false) (cat (extract 12 9 instruction) (extract 8 7 instruction))).
Definition rvc_swsp instruction := zext 56 (rvc_swsp_payload instruction).
Lemma rvc_swsp_value instruction : DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50071 instruction = rvc_swsp instruction.
Proof.
 reflexivity.
Qed.
Print Assumptions rvc_swsp_value.
Definition rvc_sdsp_payload (instruction:bits) := (cat (nseq 3 false) (cat (extract 12 10 instruction) (extract 9 7 instruction))).
Definition rvc_sdsp instruction := zext 55 (rvc_sdsp_payload instruction).
Lemma rvc_sdsp_value instruction : DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50069 instruction = rvc_sdsp instruction.
Proof.
 reflexivity.
Qed.
Print Assumptions rvc_sdsp_value.
Definition rvc_sw_payload (instruction:bits) := (cat (cat (nseq 2 false) (extract 6 6 instruction)) (cat (extract 12 10 instruction) (extract 5 5 instruction))).
Definition rvc_sw instruction := zext 57 (rvc_sw_payload instruction).
Lemma rvc_sw_value instruction : DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50067 instruction = rvc_sw instruction.
Proof.
 reflexivity.
Qed.
Print Assumptions rvc_sw_value.
Definition rvc_sd_payload (instruction:bits) := (cat (nseq 3 false) (cat (extract 12 10 instruction) (extract 6 5 instruction))).
Definition rvc_sd instruction := zext 56 (rvc_sd_payload instruction).
Lemma rvc_sd_value instruction : DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50065 instruction = rvc_sd instruction.
Proof.
 reflexivity.
Qed.
Print Assumptions rvc_sd_value.
Definition rvc_lw_payload (instruction:bits) := (cat (cat (nseq 2 false) (extract 6 6 instruction)) (cat (extract 12 10 instruction) (extract 5 5 instruction))).
Definition rvc_lw instruction := zext 57 (rvc_lw_payload instruction).
Lemma rvc_lw_value instruction : DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50063 instruction = rvc_lw instruction.
Proof.
 reflexivity.
Qed.
Print Assumptions rvc_lw_value.
Definition rvc_ld_payload (instruction:bits) := (cat (nseq 3 false) (cat (extract 12 10 instruction) (extract 6 5 instruction))).
Definition rvc_ld instruction := zext 56 (rvc_ld_payload instruction).
Lemma rvc_ld_value instruction : DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50061 instruction = rvc_ld instruction.
Proof.
 reflexivity.
Qed.
Print Assumptions rvc_ld_value.
Definition rvc_j_payload (instruction:bits) := (cat (cat (cat (nseq 1 false) (extract 5 3 instruction)) (cat (extract 11 11 instruction) (extract 2 2 instruction))) (cat (cat (extract 7 7 instruction) (extract 6 6 instruction)) (cat (extract 10 9 instruction) (cat (extract 8 8 instruction) (extract 12 12 instruction))))).
Definition rvc_j instruction := sext 52 (rvc_j_payload instruction).
Lemma rvc_j_value instruction : DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50059 instruction = rvc_j instruction.
Proof.
 change (cat (rvc_j_payload instruction) (if ~~is_zero (extract 0 0 (extract 11 11 (rvc_j_payload instruction))) then nseq 52 true else nseq 52 false) = sext (64-12) (rvc_j_payload instruction)).
 apply (ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 12).
 change (size (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50132 instruction) = 12).
 exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50132 instruction).
Qed.
Print Assumptions rvc_j_value.
Definition rvc_b_payload (instruction:bits) := (cat (cat (nseq 1 false) (cat (extract 4 3 instruction) (extract 11 10 instruction))) (cat (extract 2 2 instruction) (cat (extract 6 5 instruction) (extract 12 12 instruction)))).
Definition rvc_b instruction := sext 55 (rvc_b_payload instruction).
Lemma rvc_b_value instruction : DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50057 instruction = rvc_b instruction.
Proof.
 change (cat (rvc_b_payload instruction) (if ~~is_zero (extract 0 0 (extract 8 8 (rvc_b_payload instruction))) then nseq 55 true else nseq 55 false) = sext (64-9) (rvc_b_payload instruction)).
 apply (ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 9).
 change (size (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50119 instruction) = 9).
 exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50119 instruction).
Qed.
Print Assumptions rvc_b_value.
Definition rvc_li_payload (instruction:bits) := (cat (extract 6 2 instruction) (extract 12 12 instruction)).
Definition rvc_li instruction := sext 58 (rvc_li_payload instruction).
Lemma rvc_li_value instruction : DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50055 instruction = rvc_li instruction.
Proof.
 change (cat (rvc_li_payload instruction) (if ~~is_zero (extract 0 0 (extract 5 5 (rvc_li_payload instruction))) then nseq 58 true else nseq 58 false) = sext (64-6) (rvc_li_payload instruction)).
 apply (ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 6).
 change (size (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50113 instruction) = 6).
 exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50113 instruction).
Qed.
Print Assumptions rvc_li_value.
Definition rvc_lui_payload (instruction:bits) := (cat (nseq 12 false) (cat (extract 6 2 instruction) (extract 12 12 instruction))).
Definition rvc_lui instruction := sext 46 (rvc_lui_payload instruction).
Lemma rvc_lui_value instruction : DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50053 instruction = rvc_lui instruction.
Proof.
 change (cat (rvc_lui_payload instruction) (if ~~is_zero (extract 0 0 (extract 17 17 (rvc_lui_payload instruction))) then nseq 46 true else nseq 46 false) = sext (64-18) (rvc_lui_payload instruction)).
 apply (ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 18).
 change (size (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50106 instruction) = 18).
 exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50106 instruction).
Qed.
Print Assumptions rvc_lui_value.
Definition rvc_addi_payload (instruction:bits) := (cat (extract 6 2 instruction) (extract 12 12 instruction)).
Definition rvc_addi instruction := sext 58 (rvc_addi_payload instruction).
Lemma rvc_addi_value instruction : DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50051 instruction = rvc_addi instruction.
Proof.
 change (cat (rvc_addi_payload instruction) (if ~~is_zero (extract 0 0 (extract 5 5 (rvc_addi_payload instruction))) then nseq 58 true else nseq 58 false) = sext (64-6) (rvc_addi_payload instruction)).
 apply (ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 6).
 change (size (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50100 instruction) = 6).
 exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50100 instruction).
Qed.
Print Assumptions rvc_addi_value.
Definition rvc_addi16sp_payload (instruction:bits) := (cat (cat (nseq 4 false) (cat (extract 6 6 instruction) (extract 2 2 instruction))) (cat (extract 5 5 instruction) (cat (extract 4 3 instruction) (extract 12 12 instruction)))).
Definition rvc_addi16sp instruction := sext 54 (rvc_addi16sp_payload instruction).
Lemma rvc_addi16sp_value instruction : DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50049 instruction = rvc_addi16sp instruction.
Proof.
 change (cat (rvc_addi16sp_payload instruction) (if ~~is_zero (extract 0 0 (extract 9 9 (rvc_addi16sp_payload instruction))) then nseq 54 true else nseq 54 false) = sext (64-10) (rvc_addi16sp_payload instruction)).
 apply (ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 10).
 change (size (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50087 instruction) = 10).
 exact (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50087 instruction).
Qed.
Print Assumptions rvc_addi16sp_value.
Definition rvc_addi4spn_payload (instruction:bits) := (cat (cat (nseq 2 false) (extract 6 6 instruction)) (cat (extract 5 5 instruction) (cat (extract 12 11 instruction) (extract 10 7 instruction)))).
Definition rvc_addi4spn instruction := zext 54 (rvc_addi4spn_payload instruction).
Lemma rvc_addi4spn_value instruction : DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50047 instruction = rvc_addi4spn instruction.
Proof.
 reflexivity.
Qed.
Print Assumptions rvc_addi4spn_value.
End DUTImmediatePayloadFormats.
