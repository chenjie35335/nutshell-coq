From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require IMCPCExpectedCursorLedger CControlCaptureDecode.
Module IMCPCCompressedSuccessorShapes.
Lemma compressed family word:RVCFamilyGuards.RVCFamilyGuards.guard family word ->low 2 word!=ones 2.
Proof.
 move=>/andP[Match _]. have Low:=f_equal(low 2)(elimT eqP Match).
 have Mask:low 2(RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(RVCFamilyGuards.RVCFamilyGuards.row family)))=ones 2 by destruct family;reflexivity.
 rewrite(low_low _ (erefl true:2<=64))DecoderMaskProjection.DecoderMaskProjection.low_andB Mask in Low.
 have And:=andB1(low 2 word). rewrite size_low in And. rewrite And in Low.
 rewrite -Low. destruct family;reflexivity.
Qed.
Lemma exclude_register family word:
 (family=RVCFamilyGuards.RVCFamilyGuards.C_J \/ family=RVCFamilyGuards.RVCFamilyGuards.C_BEQZ \/ family=RVCFamilyGuards.RVCFamilyGuards.C_BNEZ) ->RVCFamilyGuards.RVCFamilyGuards.guard family word ->IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_register_jump word=false.
Proof.
 move=>Cases Guard. have Left:=RVCFamilyGuards.RVCFamilyGuards.family_selects_tag family word false Guard.
 unfold IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_register_jump.
 have JR:RVCFamilyGuards.RVCFamilyGuards.guard RVCFamilyGuards.RVCFamilyGuards.C_JR word=false.
 { case Active:(RVCFamilyGuards.RVCFamilyGuards.guard RVCFamilyGuards.RVCFamilyGuards.C_JR word);last reflexivity.
 have Other:=RVCFamilyGuards.RVCFamilyGuards.family_selects_tag RVCFamilyGuards.RVCFamilyGuards.C_JR word false Active. rewrite Left in Other.
 destruct Cases as[Case|[Case|Case]];subst family;discriminate Other. }
 have JALR:RVCFamilyGuards.RVCFamilyGuards.guard RVCFamilyGuards.RVCFamilyGuards.C_JALR word=false.
 { case Active:(RVCFamilyGuards.RVCFamilyGuards.guard RVCFamilyGuards.RVCFamilyGuards.C_JALR word);last reflexivity.
 have Other:=RVCFamilyGuards.RVCFamilyGuards.family_selects_tag RVCFamilyGuards.RVCFamilyGuards.C_JALR word false Active. rewrite Left in Other.
 destruct Cases as[Case|[Case|Case]];subst family;discriminate Other. }
 by rewrite JR JALR.
Qed.
Lemma jump_successor pc saved code:RVCFamilyGuards.RVCFamilyGuards.guard RVCFamilyGuards.RVCFamilyGuards.C_J code ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.normalized_successor pc saved code=low 39 saved.
Proof.
 move=>Guard. apply IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.compressed_branch_or_jump;first exact(compressed _ _ Guard).
 - exact(exclude_register _ _ (or_introl(erefl _)) Guard).
 - by rewrite /IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_jump Guard orbT.
Qed.
Lemma register_successor family pc saved code:
 (family=RVCFamilyGuards.RVCFamilyGuards.C_JR \/ family=RVCFamilyGuards.RVCFamilyGuards.C_JALR) ->RVCFamilyGuards.RVCFamilyGuards.guard family code ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.normalized_successor pc saved code=IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.clear_target_bit0 saved.
Proof.
 move=>Cases Guard. apply IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.compressed_register_jump;first exact(compressed _ _ Guard).
 unfold IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_register_jump. destruct Cases as[Case|Case];subst family;rewrite Guard;[exact(erefl _)|exact(orbT _)].
Qed.
End IMCPCCompressedSuccessorShapes.
