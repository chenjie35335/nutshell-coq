From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From NutProof Require FrontendIMCInstructionDomain RVCFamilyGuards RVCInstructionPatterns.
Module FrontendIMCFamilyCoverage.
Import RVCFamilyGuards.RVCFamilyGuards.
Definition families := [:: C_ADDI4SPN; C_LW; C_LD; C_SW; C_SD; C_NOP;
 C_ADDI; C_ADDIW; C_LI; C_ADDI16SP; C_LUI; C_SRLI; C_SRAI; C_ANDI;
 C_SUB; C_XOR; C_OR; C_AND; C_SUBW; C_ADDW; C_J; C_BEQZ; C_BNEZ;
 C_SLLI; C_LWSP; C_LDSP; C_JR; C_MV; C_JALR; C_ADD; C_SWSP; C_SDSP].
Lemma family_rows : map row families = FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.c_rows.
Proof. reflexivity. Qed.
Lemma legality_agrees f word :
 legal_fields f word = FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.legal (row f) word.
Proof. destruct f; reflexivity. Qed.
Theorem compressed_family word :
 FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.c_word word ->
 exists f, List.In f families /\ guard f (low 32 word).
Proof.
 move=>[index[Member[Class Legal]]].
 rewrite -family_rows in Member.
 apply List.in_map_iff in Member as[f[Row Member]]. subst index.
 exists f. split; first exact Member.
 move/andP:Class=>[Match _].
 apply/andP. split;first exact Match.
 by rewrite legality_agrees.
Qed.
Theorem compressed_decode word right :
 FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.c_word word ->
 exists f, List.In f families /\
 RVCInstructionPatterns.RVCInstructionPatterns.decode right (low 32 word) =
 RVCInstructionPatterns.RVCInstructionPatterns.tag right (row f).
Proof.
 move=>Compressed. have[f[Member Guard]]:=compressed_family word Compressed.
 exists f. split;first exact Member.
 exact(family_selects_tag f (low 32 word) right Guard).
Qed.
Print Assumptions compressed_family.
Print Assumptions compressed_decode.
End FrontendIMCFamilyCoverage.
