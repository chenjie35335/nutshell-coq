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
From NutProof Require DecoderMaskDisjoint.
From NutFixed Require Import RFPortJointSignature RFPortJointSignatureMask.
Module RFJointSignatureConflict.
Import RFJointSignature RFJointSignatureMask.
Definition overlap (a b:VarOrder.T) :=
 ((a==52447%num) && (b==56254%num)) ||
 ((a==54719%num) && (b==56219%num)) ||
 ((a==55658%num) && (b==55862%num)).
Definition separated a b := (sink a==sink b) ||
  ((overlap (gate a) (gate b) || overlap (gate b) (gate a)) ||
   (andB (padded (literal a)) (padded (pattern_bits b)) !=
    andB (padded (literal b)) (padded (pattern_bits a)))).
Lemma sizes:all (fun k=>size (padded (pattern_bits k))==32) columns.
Proof. vm_compute;reflexivity. Qed.
Lemma matrix:all (fun a=>all (separated a) columns) columns.
Proof. vm_compute;reflexivity. Qed.
Local Opaque columns.
Lemma width k (K:List.In k columns):size (padded (pattern_bits k))=32.
Proof. exact (eqP (N.all_list_member _ _ _ _ sizes K)). Qed.
Theorem possible a b word:List.In a columns -> List.In b columns ->
 pattern a word -> pattern b word ->
 sink a=sink b \/ overlap (gate a) (gate b) \/ overlap (gate b) (gate a).
Proof.
 move=> A B Left Right.
 have /orP [/eqP Same|/orP [/orP [X|X]|Bad]]:=
   N.all_list_member _ _ _ _ (N.all_list_member _ _ _ _ matrix A) B.
 - by left.
 - by right;left.
 - by right;right.
 - have No:=DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 32 word _ _ _ _
     (width a A) (width b B) Bad Left.
   exact (False_ind _ ((elimT negP No) Right)).
Qed.
Print Assumptions possible.
End RFJointSignatureConflict.
