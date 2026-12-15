From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require IMCPCCompressedSuccessorShapes IMCPCCompressedBranchShape RVCGuardLow32.
Module IMCPCSuccessorShapes.




Lemma ordinary_low32 code:NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary(low 32 code)=NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary code.
Proof. by rewrite /NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary(low_low _(erefl true:2<=32)). Qed.
Lemma increment_low32 code:NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.instruction_increment(low 32 code)=NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.instruction_increment code.
Proof. by rewrite /NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.instruction_increment ordinary_low32. Qed.
Lemma branch_low32 code:NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_branch(low 32 code)=NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_branch code.
Proof. by rewrite /NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_branch ordinary_low32 /NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch /NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode(low_low _(erefl true:7<=32)) /NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_branch !RVCGuardLow32.RVCGuardLow32.guard_low32. Qed.
Lemma jal_low32 code:NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jal(low 32 code)=NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jal code.
Proof. by rewrite /NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jal ordinary_low32 /NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jal /NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode(low_low _(erefl true:7<=32)) /NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_jump RVCGuardLow32.RVCGuardLow32.guard_low32. Qed.
Lemma jalr_low32 code:NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr(low 32 code)=NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr code.
Proof. by rewrite /NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr ordinary_low32 /NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jalr /NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode(low_low _(erefl true:7<=32)) /NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_register_jump !RVCGuardLow32.RVCGuardLow32.guard_low32. Qed.
Lemma bru_low32 code:NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(low 32 code)=NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru code.
Proof. by rewrite /NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru branch_low32 jal_low32 jalr_low32. Qed.
Lemma branch_successor pc saved code:NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_branch code ->NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.normalized_successor pc saved code=low 39 saved.
Proof.
 rewrite /NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_branch. case Encoding:(NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary code).
 - move=>Kind. move/eqP:Kind=>Opcode.
   rewrite /NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.normalized_successor /NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.normalized_successor Encoding.
   unfold NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.normalized_successor,NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch,NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jal,NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jalr,NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode in Opcode|-*. by rewrite Opcode.
 - move/orP=>[Guard|Guard].
   + exact(IMCPCCompressedBranchShape.IMCPCCompressedBranchShape.branch_successor NutProof.RVCFamilyGuards.RVCFamilyGuards.C_BEQZ pc saved code (or_introl(erefl _)) Guard).
   + exact(IMCPCCompressedBranchShape.IMCPCCompressedBranchShape.branch_successor NutProof.RVCFamilyGuards.RVCFamilyGuards.C_BNEZ pc saved code (or_intror(erefl _)) Guard).
Qed.
Lemma jal_successor pc saved code:NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jal code ->NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.normalized_successor pc saved code=low 39 saved.
Proof.
 rewrite /NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jal. case Encoding:(NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary code).
 - move=>Kind. move/eqP:Kind=>Opcode.
   rewrite /NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.normalized_successor /NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.normalized_successor Encoding.
   unfold NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.normalized_successor,NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch,NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jal,NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jalr,NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode in Opcode|-*. by rewrite Opcode.
 - exact(IMCPCCompressedSuccessorShapes.IMCPCCompressedSuccessorShapes.jump_successor _ _ _).
Qed.
Lemma jalr_successor pc saved code:NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr code ->NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.normalized_successor pc saved code=NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.clear_target_bit0 saved.
Proof.
 rewrite /NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr. case Encoding:(NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary code).
 - move=>Kind. by rewrite /NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.normalized_successor /NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.normalized_successor Encoding /NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.normalized_successor Kind.
 - move/orP=>[Guard|Guard].
   + exact(IMCPCCompressedSuccessorShapes.IMCPCCompressedSuccessorShapes.register_successor NutProof.RVCFamilyGuards.RVCFamilyGuards.C_JR pc saved code (or_introl(erefl _)) Guard).
   + exact(IMCPCCompressedSuccessorShapes.IMCPCCompressedSuccessorShapes.register_successor NutProof.RVCFamilyGuards.RVCFamilyGuards.C_JALR pc saved code (or_intror(erefl _)) Guard).
Qed.
Lemma nonbru_successor pc saved code:NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru code=false ->NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.normalized_successor pc saved code=low 39(LoFirrtl.addB_ext(low 39 pc)(NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.instruction_increment code)).
Proof.
 rewrite /NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru /NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_branch /NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jal /NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr /NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.normalized_successor /NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.normalized_successor /NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.instruction_increment.
 case Encoding:(NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary code).
 - case B:(NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch code);first discriminate. case J:(NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jal code);first discriminate. case JR:(NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jalr code);first discriminate.
   move=>_. by rewrite /NutProof.IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.normalized_successor B J JR.
 - case B:(NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_branch code);first discriminate. case J:(NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_jump code);first discriminate. case JR:(NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_register_jump code);first discriminate.
   move=>_. reflexivity.
Qed.
End IMCPCSuccessorShapes.
Print Assumptions IMCPCSuccessorShapes.nonbru_successor.
