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
From NutFixed Require Import RFPortJointSignature RFPortJointSignatureMask RFPortJointField.
From NutFixed Require Import RFPortJointWBEvaluate RFPortJointWBTable.
From NutProof Require DecoderMaskProjection.
Module RFJointWBMatch.
Import RFJointSignature RFJointSignatureMask.
(* Reuse the width-independent fragment of DUTBitwiseFunctionSelection. *)
Lemma andB_cat n a b c d : size a=n -> size c=n ->
 andB(a++b)(c++d)=andB a c++andB b d.
Proof.
 elim:n a c=>[a c|n IH a c];intros A C.
 - destruct a,c;try discriminate;reflexivity.
 - destruct a as [|x a],c as [|y c];try discriminate.
   have A':size a=n by injection A.
   have C':size c=n by injection C.
   cbn[cat]. rewrite !andB_cons (IH _ _ A' C'). reflexivity.
Qed.
Lemma andB_narrow n padding word mask : size mask=n ->
 andB(low(n+padding)word)(zext padding mask)=zext padding(andB(low n word)mask).
Proof.
 intro Size.
 have Split: n+padding=size(low(n+padding)word) by rewrite size_low.
 rewrite -(cat_low_high Split) /zext.
 rewrite (andB_cat n _ _ _ _ (size_low _ _) Size).
 rewrite (low_low _ (leq_addr padding n)).
 have Zero:=andB0(high padding(low(n+padding)word)). rewrite size_high in Zero.
 rewrite Zero. reflexivity.
Qed.
Definition query k:=zext 32 (padded (pattern_bits k)).
Definition target k:=zext 32 (padded (literal k)).
Definition result k:=RFJointWBEvaluate.evaluate (query k) (target k) RFJointWBTable.bottom RFJointWBTable.table.
Lemma sizes:all (fun k=>size (padded (pattern_bits k))==32) columns.
Proof. vm_compute;reflexivity. Qed.
Lemma lift word m v : size m=32 -> v=low 32 (andB (low 32 word) m) ->
 zext 32 v = low 64 (andB word (zext 32 m)).
Proof.
 move=> Size ->.
 have P:=low_size (zext 32 m). rewrite size_zext Size in P.
 have Q:=low_size (andB (low 32 word) m). rewrite size_andB size_low Size in Q.
 rewrite Q DecoderMaskProjection.DecoderMaskProjection.low_andB.
 change (low 64 (zext 32 m)=zext 32 m) in P. rewrite P.
 exact (Logic.eq_sym (andB_narrow 32 32 word _ Size)).
Qed.
Local Opaque columns RFJointWBTable.table.
Theorem transfer {choices phase states st te}
 (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states st te) k v :
 let s:=C.current_values st in List.In k columns ->
 pattern k (low 32 (Store.acc 83858%num s)) -> result k=Some v ->
 Store.acc 85771%num s=v.
Proof.
 move=> s K /eqP H Eval.
 have Size:=eqP (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ sizes K).
 have Len:size (query k)=64 by rewrite /query size_zext Size.
 exact (RFJointWBTable.selected snap _ _ _ Len (lift _ _ _ Size H) Eval).
Qed.
Print Assumptions transfer.
End RFJointWBMatch.
