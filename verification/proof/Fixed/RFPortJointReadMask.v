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
From NutProof Require DecoderMaskDisjoint.
From NutFixed Require Import RFPortJointReadRows RFPortJointReadWord.
Module RFJointReadMask.
Import RFJointReadRows.
Local Notation nodes:=CheckerSnapshot.CheckerSnapshot.nodes.
Definition padded (bs:bits):=zext (32-size bs) bs.
Definition pattern k word:=(padded (literal k)==low 32 (andB word (padded (pattern_bits k)))).
Lemma width k:size (padded (pattern_bits k))=32.
Proof. destruct k;reflexivity. Qed.
Lemma conflict a b:
 (gate a==gate b) || (andB (padded (literal a)) (padded (pattern_bits b)) !=
  andB (padded (literal b)) (padded (pattern_bits a))).
Proof. destruct a,b;vm_compute;reflexivity. Qed.
Lemma disjoint a b word:
 pattern a word -> pattern b word -> gate a=gate b.
Proof.
 move=> A B. have /orP [/eqP Eq|Bad]:=conflict a b;first exact Eq.
 have No:=DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 32 word _ _ _ _
   (width a) (width b) Bad A.
 exact (False_ind _ ((elimT negP No) B)).
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Actual.
Context {choices phase states state te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma compare k : Store.acc (cmp k) s=[::pattern k (Store.acc 19145%num s)].
Proof.
 have Em:=nodes snap _ _ (member k (node (mask k) (@Eprim_binop VarOrder.T Band (ref 19145%num) (lit (pattern_bits k)))) ltac:(by left)).
 have Ec:=nodes snap _ _ (member k (node (cmp k) (@Eprim_binop VarOrder.T (Bcomp Beq) (lit (literal k)) (ref (mask k)))) ltac:(right;by left)).
 have [T V]:=band_literal_node _ _ _ _ _ _ _ _ _ _ (proj1 (small k)) Logic.eq_refl (RFJointReadWord.typed snap) Em.
 have Size:size (Store.acc (mask k) s) = 32 by rewrite V fit_uint_low size_low.
 have Eq:=equal_literal_node _ _ _ _ _ _ _ _ _ _ (proj2 (small k)) Logic.eq_refl Size T Ec.
 by rewrite Eq V fit_uint_low.
Qed.
Lemma from_gate k :
 is_zero (Store.acc (gate k) s)=false -> pattern k (Store.acc 19145%num s).
Proof.
 move=> On. have Eq:=compare k.
 case Match:(pattern k (Store.acc 19145%num s)) in Eq |- *;first reflexivity.
 case E:(extra k)=>[[flag id]|];last by rewrite (direct k E) Eq in On.
 have N1:=nodes snap _ _ (member k (node flag (@Eprim_binop VarOrder.T (Bcomp Bneq) (ref id) zero))
    ltac:(do 5 right;rewrite /more E;by left)).
 have N2:=nodes snap _ _ (member k (node (gate k) (@Eprim_binop VarOrder.T Band (ref (cmp k)) (ref flag)))
    ltac:(do 5 right;rewrite /more E;right;by left)).
 have N3:=nodes snap _ _ (member k (node (cmp k) (@Eprim_binop VarOrder.T (Bcomp Beq) (lit (literal k)) (ref (mask k)))) ltac:(right;by left)).
 have T1:TE.vtyp flag te=Fuint 1:=proj1 N1.
 have T3:TE.vtyp (cmp k) te=Fuint 1:=proj1 N3.
 have [w [_ Value]]:=proj2 N1. rewrite -(proj1 N1) T1 in Value.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ N2 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V.
 cbn [L.type_of_fexpr ref] in V. rewrite T3 T1 in V.
 change (Store.acc (gate k) s=C.fit (Fuint 1) (andB (zext 0 (Store.acc (cmp k) s)) (zext 0 (Store.acc flag s)))) in V.
 have Sz:size (Store.acc flag s) = 1 by rewrite Value fit_uint_low size_low.
 rewrite V Eq !zext0 !fit_uint_low in On.
 move:On Sz. by case:(Store.acc flag s)=>[|[] [|x xs]].
Qed.
End Actual.
Print Assumptions from_gate.
Print Assumptions disjoint.
End RFJointReadMask.
