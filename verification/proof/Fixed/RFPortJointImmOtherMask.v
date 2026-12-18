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
From NutFixed Require Import RFPortJointSignature RFPortJointImmOther RFPortJointReadWord.
From NutFixed Require Import RFPortJointSignatureMask ForwardNodes.
From NutFixed Require Import RFPortJointSignatureConflict RFPortJointSignatureFlags.
From NutProof Require DecoderMaskDisjoint.
Module RFJointImmOtherMask.
Import RFJointSignature RFJointSignatureMask RFJointImmOther.
Local Notation nodes:=CheckerSnapshot.CheckerSnapshot.nodes.
Lemma parts k : List.In k others ->
 (size (pattern_bits k)<=32 /\ size (literal k)<=32) /\
 is_true (match extra k with Direct=>gate k==cmp k|Boolean _=>true|Other flag=>flag \in flags end).
Proof.
 move=> K. have /and3P [A B C]:=N.all_list_member _ _ _ _ checks K.
 exact (conj (conj A B) C).
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Actual.
Context {choices phase states state te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma compare k (K:List.In k others) : Store.acc (cmp k) s=[::pattern k (Store.acc 19145%num s)].
Proof.
 have Em:=nodes snap _ _ (member k K (node (mask k) (@Eprim_binop VarOrder.T Band (ref 19145%num) (lit (pattern_bits k)))) ltac:(by left)).
 have Ec:=nodes snap _ _ (member k K (node (cmp k) (@Eprim_binop VarOrder.T (Bcomp Beq) (lit (literal k)) (ref (mask k)))) ltac:(right;by left)).
 have [T V]:=band_literal_node _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 (parts k K))) Logic.eq_refl (RFJointReadWord.typed snap) Em.
 have Size:size (Store.acc (mask k) s) = 32 by rewrite V fit_uint_low size_low.
 have Eq:=equal_literal_node _ _ _ _ _ _ _ _ _ _ (proj2 (proj1 (parts k K))) Logic.eq_refl Size T Ec.
 by rewrite Eq V fit_uint_low.
Qed.

Lemma sizes:all (fun b=>size (padded (pattern_bits b))==32) others.
Proof. vm_compute;reflexivity. Qed.
Definition separate a b := (gate b != gate a) &&
 (andB (padded (literal a)) (padded (pattern_bits b)) !=
    andB (padded (literal b)) (padded (pattern_bits a))).
Lemma relation:all (fun a=>all (separate a) others) columns.
Proof. vm_compute;reflexivity. Qed.
Lemma direct:all (fun b=>gate b==cmp b) others.
Proof. vm_compute;reflexivity. Qed.
Definition permits x:=RFJointSignatureFlags.permits x || (x \in map gate others).
Local Opaque columns others.
Theorem selected a x: List.In a columns -> is_zero (Store.acc (gate a) s)=false ->
 permits x -> ForwardNodes.CSRRead.enabled s x=(x==gate a).
Proof.
 move=> A X /orP[Ok|O];first exact (RFJointSignatureFlags.selected snap a x A X Ok).
 have [b [Eq B]]:=proj1 (List.in_map_iff gate others x) (N.mem_to_list_in _ _ O).
 subst x. have /andP [Neq Bad]:=N.all_list_member _ _ _ _ (N.all_list_member _ _ _ _ relation A) B.
 have Width:=eqP (N.all_list_member _ _ _ _ sizes B).
 have No:=DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 32 _ _ _ _ _
     (RFJointSignatureConflict.width a A) Width Bad (RFJointSignatureMask.from_gate snap a A X).
 rewrite (negbTE Neq) /ForwardNodes.CSRRead.enabled (eqP (N.all_list_member _ _ _ _ direct B)) (compare b B).
 change (~~is_zero [::pattern b (Store.acc 19145%num s)]=false).
 by rewrite /pattern (negbTE No).
Qed.
End Actual.
Print Assumptions selected.
End RFJointImmOtherMask.
