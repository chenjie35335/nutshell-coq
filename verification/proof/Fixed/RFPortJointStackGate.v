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
Module RFJointStackGate.
Import RFJointSignature RFJointSignatureMask.
Local Notation nodes:=CheckerSnapshot.CheckerSnapshot.nodes.
Definition cut f:=if f==75505%num then 75507%num else if f==75454%num then 75456%num
  else if f==73992%num then 73994%num else 75255%num.
Definition test f:= ForwardNodes.CSRRead.hit (cut f) (RFJointBits.ext 11 7 19145%num) &&
 ForwardNodes.CSRRead.hit f (@Eprim_binop VarOrder.T (Bcomp Bneq) (ref (cut f)) (lit [::false])).
Definition stack k:=match extra k with Other f=>test f | _=>false end.
Definition same_bits r k:= stack k &&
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
Lemma test_nonzero f: test f ->
 extract 11 7 (Store.acc 19145%num s)<>zeros 5 ->
 TE.vtyp f te=Fuint 1 /\ Store.acc f s=[::true].
Proof.
 move/andP=>[Raw Flag] NZ.
 have [T [Val L]]:=RFJointBits.raw snap _ _ _ _ Raw.
 have [Ty V]:=ForwardNodes.CSRRead.read snap _ _ Flag Logic.eq_refl.
 split;first exact Ty.
 rewrite LoExpressionFacts.value_binary !value_ref value_literal in V.
 cbn [L.type_of_fexpr ref lit] in V. rewrite T Val in V.
 have Size:size (Store.acc f s)= 1 by rewrite V fit_uint_low size_low.
 apply RFJointReadTree.asserted;first exact Size.
 case H:(is_zero (Store.acc f s));last reflexivity.
 exfalso. apply NZ. apply RFJointNoWriter.exactly;first exact L.
 rewrite V in H. exact H.
Qed.
Lemma fires k (K:List.In k columns) :
 stack k -> pattern k (Store.acc 19145%num s) ->
 extract 11 7 (Store.acc 19145%num s)<>zeros 5 ->
 is_zero (Store.acc (gate k) s)=false.
Proof.
 move=> Flag Pattern NZ. have Eq:=RFJointSignatureMask.compare snap k K.
 rewrite Pattern in Eq.
 have N3:=nodes snap _ _ (member k K (node (cmp k) (@Eprim_binop VarOrder.T (Bcomp Beq) (lit (literal k)) (ref (mask k)))) ltac:(right;by left)).
 have T3:TE.vtyp (cmp k) te=Fuint 1:=proj1 N3.
 unfold stack in Flag.
 case E:(extra k)=>[|b|flag] in Flag;try discriminate.
 have [T1 E1]:=test_nonzero flag Flag NZ.
 have N2:=nodes snap _ _ (member k K (node (gate k) (@Eprim_binop VarOrder.T Band (ref (cmp k)) (ref flag)))
     ltac:(rewrite /gates E;right;right;by left)).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ N2 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V.
 cbn [L.type_of_fexpr ref] in V. rewrite T3 T1 in V.
 change (Store.acc (gate k) s=C.fit (Fuint 1) (andB (zext 0 (Store.acc (cmp k) s)) (zext 0 (Store.acc flag s)))) in V.
 by rewrite V Eq E1.
Qed.
Theorem hit word r k :
 List.In k columns -> RFJointKindInverse.matched word r -> same_bits r k ->
 Store.acc 19145%num s=low 32 word -> extract 11 7 (Store.acc 19145%num s)<>zeros 5 -> is_zero (Store.acc (gate k) s)=false.
Proof.
 move=> K M H Eq NZ. have /andP[/andP[A _] _]:=H.
 have Pat:pattern k (Store.acc 19145%num s) by rewrite Eq (equal _ _ _ M H).
 exact (fires _ K A Pat NZ).
Qed.
End Actual.
Print Assumptions hit.
End RFJointStackGate.
