From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require Import RVCInstructionPatterns.
Module RVCFamilyGuards.
(* RV64 C family side conditions mirror CExtension.scala. Connecting the
   generated reference enable to these concrete guards remains an adapter
   obligation; no legal-trace premise is introduced here. *)
Inductive family := C_ADDI4SPN | C_LW | C_LD | C_SW | C_SD | C_NOP | C_ADDI | C_ADDIW | C_LI | C_ADDI16SP | C_LUI | C_SRLI | C_SRAI | C_ANDI | C_SUB | C_XOR | C_OR | C_AND | C_SUBW | C_ADDW | C_J | C_BEQZ | C_BNEZ | C_SLLI | C_LWSP | C_LDSP | C_JR | C_MV | C_EBREAK | C_JALR | C_ADD | C_SWSP | C_SDSP.
Definition row f := match f with
| C_ADDI4SPN=>0
| C_LW=>1
| C_LD=>2
| C_SW=>3
| C_SD=>4
| C_NOP=>5
| C_ADDI=>6
| C_ADDIW=>7
| C_LI=>8
| C_ADDI16SP=>9
| C_LUI=>10
| C_SRLI=>11
| C_SRAI=>12
| C_ANDI=>13
| C_SUB=>14
| C_XOR=>15
| C_OR=>16
| C_AND=>17
| C_SUBW=>18
| C_ADDW=>19
| C_J=>20
| C_BEQZ=>21
| C_BNEZ=>22
| C_SLLI=>23
| C_LWSP=>24
| C_LDSP=>25
| C_JR=>26
| C_MV=>27
| C_EBREAK=>28
| C_JALR=>29
| C_ADD=>30
| C_SWSP=>31
| C_SDSP=>32
end.
Definition rd_nonzero word := extract 11 7 word != zeros 5.
Definition rs2_nonzero word := extract 6 2 word != zeros 5.
Definition nzimm word := extract 6 2 word ++ extract 12 12 word != zeros 6.
Definition legal_fields f word := match f with
 | C_ADDI4SPN => extract 12 5 word != zeros 8
 | C_ADDI => rd_nonzero word && nzimm word
 | C_ADDIW | C_LI | C_LWSP | C_LDSP | C_JR | C_JALR => rd_nonzero word
 | C_ADDI16SP => nzimm word
 | C_LUI => rd_nonzero word && (extract 11 7 word != from_nat 5 2) && nzimm word
 | C_SRLI | C_SRAI => nzimm word
 | C_SLLI => rd_nonzero word && nzimm word
 | C_MV | C_ADD => rd_nonzero word && rs2_nonzero word
 | _ => true end.
Definition guard f word := RVCInstructionPatterns.RVCInstructionPatterns.matches (row f) word && legal_fields f word.
Lemma row_bound f : row f<33.
Proof. destruct f; reflexivity. Qed.
Lemma guard_implies_class f word : guard f word -> RVCInstructionPatterns.RVCInstructionPatterns.class_guard (row f) word.
Proof.
 move=> /andP[Match Legal]. apply/andP. split; first exact Match.
 destruct f; cbn [row legal_fields RVCInstructionPatterns.RVCInstructionPatterns.exclusion] in Legal |- *; try exact (erefl true).
 all: repeat match goal with H:is_true (_ && _) |- _ => move/andP:H=>[? ?] end; assumption.
Qed.
Theorem family_selects_tag f word right : guard f word ->
 RVCInstructionPatterns.RVCInstructionPatterns.decode right word=RVCInstructionPatterns.RVCInstructionPatterns.tag right (row f).
Proof. intro Guard. exact (RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag (row f) word right (row_bound f) (guard_implies_class f word Guard)). Qed.
Print Assumptions family_selects_tag.
End RVCFamilyGuards.
