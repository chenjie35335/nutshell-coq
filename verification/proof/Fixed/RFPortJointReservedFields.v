From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone LoRootInstances.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath.
From NutProof Require Import DecoderMaskMismatchProjection BooleanNodeZero OpcodeWordProjection.
From NutFixed Require Import CSRPortFrontendTypes.
From NutFixed Require Import RFPortJointReservedRows.
Module RFJointReservedFields.
Import RFJointReservedRows.
Lemma field b h l:h+1<=16 -> extract h l (low 16 b)=extract h l b.
Proof. by move=> Bound;rewrite /extract (low_low _ Bound). Qed.
Lemma stack b: extract 1 0 b=zeros 2 -> extract 15 13 b=zeros 3 -> extract 12 5 b=zeros 8 ->
 low 16 b \in reserved.
Proof.
 rewrite -(field b 1 0 Logic.eq_refl) -(field b 15 13 Logic.eq_refl) -(field b 12 5 Logic.eq_refl).
 have Size:size (low 16 b)= 16 by rewrite size_low.
 move:Size. generalize (low 16 b)=>w.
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
 inversion L; inversion H; inversion Z;subst;clear L H Z.
 by case:b2;case:b3;case:b4.
Qed.
Lemma upper b: extract 1 0 b=[::true;false] -> extract 15 13 b=[::true;true;false] -> extract 6 2 b ++ extract 12 12 b=zeros 6 ->
 low 16 b \in reserved.
Proof.
 rewrite -(field b 1 0 Logic.eq_refl) -(field b 15 13 Logic.eq_refl) -(field b 6 2 Logic.eq_refl) -(field b 12 12 Logic.eq_refl).
 have Size:size (low 16 b)= 16 by rewrite size_low.
 move:Size. generalize (low 16 b)=>w.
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
 inversion L; inversion H; inversion Z;subst;clear L H Z.
 by case:b7;case:b8;case:b9;case:b10;case:b11.
Qed.
Print Assumptions stack.
Print Assumptions upper.
End RFJointReservedFields.
