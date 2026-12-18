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
From NutFixed Require Import RFPortJointSignature RFPortJointSignatureMask RFPortJointSignatureBits
 RFPortJointSignatureExtras RFPortJointSignatureConflict.
Module RFJointSignatureUnique.
Import RFJointSignature RFJointSignatureMask RFJointSignatureConflict.
Local Opaque columns lo_module_0_stmts TE.vtyp.
Section Run.
Context {choices phase states state te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Definition live k:=is_zero (Store.acc (gate k) s)=false.
Lemma exclusive a b:List.In a columns -> List.In b columns ->
 live a -> live b -> overlap (gate a) (gate b) -> False.
Proof.
 move=> A B X Y.
 have P:=from_gate snap a A X. have Q:=from_gate snap b B Y.
 unfold live in X,Y.
 move/orP=>[/orP [/andP [_ /eqP H]|/andP [/eqP G /eqP H]]|/andP [/eqP G /eqP H]].
 - rewrite H (RFJointSignatureExtras.disabled snap) in Y. discriminate.
 - have R:=RFJointSignatureBits.jalr b _ B H Q.
   rewrite G (RFJointSignatureExtras.no_add snap R) in X. discriminate.
 - have R:=RFJointSignatureBits.sp a _ A G P.
   rewrite H (RFJointSignatureExtras.no_lui snap R) in Y. discriminate.
Qed.
Theorem unique a b:List.In a columns -> List.In b columns -> live a -> live b -> sink a=sink b.
Proof.
 move=> A B X Y.
 have [Same|[AB|BA]]:=possible a b _ A B (from_gate snap a A X) (from_gate snap b B Y).
 - exact Same.
 - exact (False_ind _ (exclusive a b A B X Y AB)).
 - exact (False_ind _ (exclusive b a B A Y X BA)).
Qed.
End Run.
Print Assumptions unique.
End RFJointSignatureUnique.
