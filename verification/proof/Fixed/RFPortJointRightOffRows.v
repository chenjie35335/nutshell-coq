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
 RFPortJointSignatureConflict RFPortJointSignatureExtras RFPortJointRightNonwriter RFPortJointRightNonwriterMask RFPortJointOverlaps.
From NutProof Require DecoderMaskDisjoint.
Module RFJointRightOffRows.
Import RFJointSignature RFJointSignatureMask RFJointSignatureBits.
Definition separate a b :=
 ((gate a==56219%num) && fixes b 11 7 (zeros 5)) ||
 ((gate a==54719%num) && fixes b 6 2 (zeros 5)) ||
 ((gate a==55697%num) && fixes b 11 7 (zeros 5)) ||
 ((gate a==54835%num) && fixes b 6 2 (zeros 5)) ||
 (andB (padded (literal a)) (padded (pattern_bits b)) !=
    andB (padded (literal b)) (padded (pattern_bits a))).
Lemma relation:all (fun a=>all (separate a) RFJointRightNonwriter.others) columns.
Proof. vm_compute; reflexivity. Qed.
Lemma sizes:all (fun b=>size (padded (pattern_bits b))==32) RFJointRightNonwriter.others.
Proof. vm_compute; reflexivity. Qed.
Local Opaque columns RFJointRightNonwriter.others lo_module_0_stmts TE.vtyp.
Section Run.
Context {choices phase states state te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem excluded a b:List.In a columns -> List.In b RFJointRightNonwriter.others ->
 is_zero (Store.acc (gate a) s)=false -> is_zero (Store.acc (gate b) s)=true.
Proof.
 move=> A B Left. case E:(is_zero (Store.acc (gate b) s));first reflexivity.
 have P:=RFJointSignatureMask.from_gate snap a A Left.
 have Q:=RFJointRightNonwriterMask.from_gate snap b B E.
 have Test:=N.all_list_member _ _ _ _ (N.all_list_member _ _ _ _ relation A) B.
 unfold separate in Test.
 move/orP:Test=>[/orP [/orP [/orP [/andP [/eqP G F]|/andP [/eqP G F]]|/andP [/eqP G F]]|/andP [/eqP G F]]|Bad].
 - have R:=field b 11 7 (zeros 5) _ Logic.eq_refl F Q.
   rewrite G (RFJointOverlaps.no_jalr snap R) in Left. discriminate.
 - have R:=field b 6 2 (zeros 5) _ Logic.eq_refl F Q.
   rewrite G (RFJointSignatureExtras.no_add snap R) in Left. discriminate.
 - have R:=field b 11 7 (zeros 5) _ Logic.eq_refl F Q.
   rewrite G (RFJointOverlaps.no_addi snap R) in Left. discriminate.
 - have R:=field b 6 2 (zeros 5) _ Logic.eq_refl F Q.
   rewrite G (RFJointOverlaps.no_mv snap R) in Left. discriminate.
 - have Width:size (padded (pattern_bits b))=32:=eqP (N.all_list_member _ _ _ _ sizes B).
   have No:=DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 32 _ _ _ _ _
     (RFJointSignatureConflict.width a A) Width Bad P.
   exact (False_ind _ ((elimT negP No) Q)).
Qed.
End Run.
Print Assumptions excluded.
End RFJointRightOffRows.
