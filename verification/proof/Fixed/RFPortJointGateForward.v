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
Module RFJointGateForward.
Import RFJointSignature RFJointSignatureMask.
Local Notation nodes:=CheckerSnapshot.CheckerSnapshot.nodes.
Definition clean k:=match extra k with Direct=>true | Boolean b=>b | Other _=>false end.
Definition same_bits r k:= clean k &&
 (padded (literal k)==low 32 (RFJointKindClass.literal r)) &&
 (padded (pattern_bits k)==low 32 (RFJointKindClass.query r)).
Lemma equal word r k:
 RFJointKindInverse.matched word r -> same_bits r k ->
 pattern k (low 32 word)=true.
Proof.
 move=> Match /andP[/andP[_ /eqP A] /eqP B].
 change (RFJointKindClass.literal r=low 64 (andB word (RFJointKindClass.query r))) in Match.
 rewrite /pattern A B Match (low_low _ (Logic.eq_refl true:32<=64)).
 by rewrite -DecoderMaskProjection.DecoderMaskProjection.low_andB (low_low _ (leqnn 32)) eqxx.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Actual.
Context {choices phase states state te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma fires k (K:List.In k columns) :
 clean k -> pattern k (Store.acc 19145%num s) ->
 is_zero (Store.acc (gate k) s)=false.
Proof.
 move=> Flag Pattern. have Eq:=RFJointSignatureMask.compare snap k K.
 rewrite Pattern in Eq.
 have Link:=proj2 (parts k K).
 have N3:=nodes snap _ _ (member k K (node (cmp k) (@Eprim_binop VarOrder.T (Bcomp Beq) (lit (literal k)) (ref (mask k)))) ltac:(right;by left)).
 have T3:TE.vtyp (cmp k) te=Fuint 1:=proj1 N3.
 unfold clean in Flag.
 case E:(extra k)=>[|b|flag] in Link Flag;last discriminate.
 - by rewrite (eqP Link) Eq.
 - have N2:=nodes snap _ _ (member k K (node (gate k) (@Eprim_binop VarOrder.T Band (ref (cmp k)) (lit [::b])))
      ltac:(rewrite /gates E;right;right;by left)).
   have [_ V]:=node_legacy _ _ _ _ _ _ _ N2 Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary in V.
   cbn [L.type_of_fexpr ref lit] in V. rewrite T3 in V.
   change (Store.acc (gate k) s=C.fit (Fuint 1) (andB (zext 0 (Store.acc (cmp k) s)) (zext 0 [::b]))) in V.
   by rewrite V Eq Flag.
Qed.
Theorem hit word r k :
 List.In k columns -> RFJointKindInverse.matched word r -> same_bits r k ->
 Store.acc 19145%num s=low 32 word -> is_zero (Store.acc (gate k) s)=false.
Proof.
 move=> K M H Eq. have /andP[/andP[A _] _]:=H.
 apply (fires _ K A). by rewrite Eq (equal _ _ _ M H).
Qed.
End Actual.
Print Assumptions hit.
End RFJointGateForward.
