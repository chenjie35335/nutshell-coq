From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require IMCPCCompressedSuccessorShapes.
Module IMCPCCompressedBranchShape.




Lemma branch_successor family pc saved code:
 (family=RVCFamilyGuards.RVCFamilyGuards.C_BEQZ \/ family=RVCFamilyGuards.RVCFamilyGuards.C_BNEZ) ->RVCFamilyGuards.RVCFamilyGuards.guard family code ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.normalized_successor pc saved code=low 39 saved.
Proof.
 move=>Cases Guard. apply IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.compressed_branch_or_jump;first exact(IMCPCCompressedSuccessorShapes.IMCPCCompressedSuccessorShapes.compressed _ _ Guard).
 - apply(IMCPCCompressedSuccessorShapes.IMCPCCompressedSuccessorShapes.exclude_register family code);last exact Guard. right. exact Cases.
 - unfold IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_branch. destruct Cases as[Case|Case];subst family;rewrite Guard ?orbT;reflexivity.
Qed.
Print Assumptions branch_successor.
End IMCPCCompressedBranchShape.
