From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import RFPortLoadReference.
From NutProof Require DecoderMaskProjection.
From NutFixed Require Import RFPortJointSignature RFPortJointSignatureTypes RFPortJointReadWord.
From NutFixed Require Import RFPortJointSignatureMask RFPortJointKindClass RFPortJointKindInverse.
From NutFixed Require Import RFPortJointBits RFPortJointNoWriter ForwardNodes CheckerRows RFPortJointReadTree.
From NutFixed Require Import RFPortJointWBMatch.
Module RFJointReservedPatterns.
Import RFJointSignature RFJointSignatureMask.
Definition stack:=Row 55634%num 55526%num 70266%num 70268%num (Other 70265%num) [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: false].
Lemma stack_in:List.In stack columns.
Proof. do 34 right. by left. Qed.
Definition sp:=Row 55672%num 55658%num 73997%num 74001%num (Other 73996%num) [:: true; true; false; false; false; false; false; true; true; true; true; true; false; true; true; true] [:: true; false; false; false; false; false; false; false; true; false; false; false; false; true; true].
Lemma sp_in:List.In sp columns.
Proof. do 35 right. by left. Qed.
Definition upper:=Row 55970%num 55862%num 73984%num 73991%num (Other 73983%num) [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; true].
Lemma upper_in:List.In upper columns.
Proof. do 37 right. by left. Qed.
Lemma project k b : size (pattern_bits k)= 16 ->
 padded (literal k)=low 32 (zext 16 (andB (low 16 b) (pattern_bits k))) ->
 pattern k (low 32 b).
Proof.
 move=> Len Eq. apply/eqP. unfold padded at 2. rewrite Len.
 rewrite (RFJointWBMatch.andB_narrow 16 16 b _ Len). exact Eq.
Qed.
Lemma field b h l:h+1<=16 -> extract h l (low 16 b)=extract h l b.
Proof. by move=> Bound;rewrite /extract (low_low _ Bound). Qed.
Lemma stack_ok b: extract 1 0 b=zeros 2 -> extract 15 13 b=zeros 3 ->
 pattern stack (low 32 b).
Proof.
 move=> A B. apply project;first reflexivity.
 rewrite -(field b 1 0 Logic.eq_refl) in A. rewrite -(field b 15 13 Logic.eq_refl) in B.
 have Size:size (low 16 b)= 16 by rewrite size_low.
 move:Size A B. generalize (low 16 b)=>w.
 case:w=>[|b0 w];first discriminate.
 case:w=>[|b1 w];first discriminate.
 case:w=>[|b2 w];first discriminate.
 case:w=>[|b3 w];first discriminate.
 case:w=>[|b4 w];first discriminate.
 case:w=>[|b5 w];first discriminate.
 case:w=>[|b6 w];first discriminate.
 case:w=>[|b7 w];first discriminate.
 case:w=>[|b8 w];first discriminate.
 case:w=>[|b9 w];first discriminate.
 case:w=>[|b10 w];first discriminate.
 case:w=>[|b11 w];first discriminate.
 case:w=>[|b12 w];first discriminate.
 case:w=>[|b13 w];first discriminate.
 case:w=>[|b14 w];first discriminate.
 case:w=>[|b15 w];first discriminate.
 case:w=>[|q w];last discriminate. move=> _ L H.
 inversion L; inversion H;subst.
 cbn [pattern_bits stack]. by rewrite !andB_cons ?andbF ?andbT.
Qed.
Lemma sp_ok b: extract 1 0 b=[::true;false] -> extract 15 13 b=[::true;true;false] -> extract 11 7 b=from_nat 5 2 ->
 pattern sp (low 32 b).
Proof.
 move=> A B D. apply project;first reflexivity.
 rewrite -(field b 1 0 Logic.eq_refl) in A. rewrite -(field b 15 13 Logic.eq_refl) in B.
 rewrite -(field b 11 7 Logic.eq_refl) in D.
 have Size:size (low 16 b)= 16 by rewrite size_low.
 move:Size A B D. generalize (low 16 b)=>w.
 case:w=>[|b0 w];first discriminate.
 case:w=>[|b1 w];first discriminate.
 case:w=>[|b2 w];first discriminate.
 case:w=>[|b3 w];first discriminate.
 case:w=>[|b4 w];first discriminate.
 case:w=>[|b5 w];first discriminate.
 case:w=>[|b6 w];first discriminate.
 case:w=>[|b7 w];first discriminate.
 case:w=>[|b8 w];first discriminate.
 case:w=>[|b9 w];first discriminate.
 case:w=>[|b10 w];first discriminate.
 case:w=>[|b11 w];first discriminate.
 case:w=>[|b12 w];first discriminate.
 case:w=>[|b13 w];first discriminate.
 case:w=>[|b14 w];first discriminate.
 case:w=>[|b15 w];first discriminate.
 case:w=>[|q w];last discriminate. move=> _ L H Z.
 inversion L; inversion H; inversion Z;subst.
 cbn [pattern_bits sp]. by rewrite !andB_cons ?andbF ?andbT.
Qed.
Lemma upper_ok b: extract 1 0 b=[::true;false] -> extract 15 13 b=[::true;true;false] ->
 pattern upper (low 32 b).
Proof.
 move=> A B. apply project;first reflexivity.
 rewrite -(field b 1 0 Logic.eq_refl) in A. rewrite -(field b 15 13 Logic.eq_refl) in B.
 have Size:size (low 16 b)= 16 by rewrite size_low.
 move:Size A B. generalize (low 16 b)=>w.
 case:w=>[|b0 w];first discriminate.
 case:w=>[|b1 w];first discriminate.
 case:w=>[|b2 w];first discriminate.
 case:w=>[|b3 w];first discriminate.
 case:w=>[|b4 w];first discriminate.
 case:w=>[|b5 w];first discriminate.
 case:w=>[|b6 w];first discriminate.
 case:w=>[|b7 w];first discriminate.
 case:w=>[|b8 w];first discriminate.
 case:w=>[|b9 w];first discriminate.
 case:w=>[|b10 w];first discriminate.
 case:w=>[|b11 w];first discriminate.
 case:w=>[|b12 w];first discriminate.
 case:w=>[|b13 w];first discriminate.
 case:w=>[|b14 w];first discriminate.
 case:w=>[|b15 w];first discriminate.
 case:w=>[|q w];last discriminate. move=> _ L H.
 inversion L; inversion H;subst.
 cbn [pattern_bits upper]. by rewrite !andB_cons ?andbF ?andbT.
Qed.
Print Assumptions stack_ok.
Print Assumptions upper_ok.
Print Assumptions sp_ok.
End RFJointReservedPatterns.
