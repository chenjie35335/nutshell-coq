From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel CSRPortData CSRPortValueIntent CSRPortValuePolicy.
Module CSRPortTvalPrior.
Import CSRPortData.CSRPortData CSRPortValueInstructions CSRPortValuePolicy.
Definition aligned s :=
 (active s 65191%num=true -> active s 65265%num=true) /\
 (active s 65038%num=true -> active s 65116%num=true) /\
 (active s 65014%num=true -> active s 65028%num=true -> active s 65032%num=true) /\
 (active s 64988%num=true -> active s 65004%num=true -> active s 65008%num=true) /\
 (active s 64962%num=true -> active s 64978%num=true -> active s 64982%num=true) /\
 (active s 64936%num=true -> active s 64952%num=true -> active s 64956%num=true) /\
 (active s 64910%num=true -> active s 64926%num=true -> active s 64930%num=true) /\
 (active s 64884%num=true -> active s 64900%num=true -> active s 64904%num=true). 
Lemma omit s : aligned s -> source_41194 s=None.
Proof.
 move=> [H0 [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]]].
 have P0:source_65039 s=None.
 { unfold source_65039,source_65192,branch.
   case A:(active s 65191%num);last reflexivity.
   by rewrite (H0 A). }
 have P1:source_65015 s=None.
 { unfold source_65015,source_65040,branch.
   rewrite P0. case A:(active s 65038%num);last reflexivity.
   by rewrite (H1 A). }
 have P2:source_64989 s=None.
 { unfold source_64989,source_65016,source_65029,branch.
   rewrite P1. case A:(active s 65014%num);last reflexivity.
   case B:(active s 65028%num);last reflexivity.
   by rewrite (H2 A B). }
 have P3:source_64963 s=None.
 { unfold source_64963,source_64990,source_65005,branch.
   rewrite P2. case A:(active s 64988%num);last reflexivity.
   case B:(active s 65004%num);last reflexivity.
   by rewrite (H3 A B). }
 have P4:source_64937 s=None.
 { unfold source_64937,source_64964,source_64979,branch.
   rewrite P3. case A:(active s 64962%num);last reflexivity.
   case B:(active s 64978%num);last reflexivity.
   by rewrite (H4 A B). }
 have P5:source_64911 s=None.
 { unfold source_64911,source_64938,source_64953,branch.
   rewrite P4. case A:(active s 64936%num);last reflexivity.
   case B:(active s 64952%num);last reflexivity.
   by rewrite (H5 A B). }
 have P6:source_64885 s=None.
 { unfold source_64885,source_64912,source_64927,branch.
   rewrite P5. case A:(active s 64910%num);last reflexivity.
   case B:(active s 64926%num);last reflexivity.
   by rewrite (H6 A B). }
 have P7:source_41194 s=None.
 { unfold source_41194,source_64886,source_64901,branch.
   rewrite P6. case A:(active s 64884%num);last reflexivity.
   case B:(active s 64900%num);last reflexivity.
   by rewrite (H7 A B). }
 exact P7.
Qed.
Print Assumptions omit.
End CSRPortTvalPrior.
