From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import TLBAddressBuilders TLBPageAddressShape.
Module TLBAddressFields.
Import TLBAddressBuilders CheckerRows.CheckerRows.
Definition vpn_index n va:=NBitsDef.extract (n*9+20) (n*9+12) va.
Definition ppn (root:bool) value :=
 if root then NBitsDef.extract 43 0 value else NBitsDef.extract 53 10 value.
Definition physical (value:bits):=zext 24 (low 20 value).
Definition ref_addr := TLBPageAddressShape.TLBPageAddressShape.address.
Lemma displaced v n: n = 2 \/ n = 1 \/ n = 0 ->
 index n (C.fit (Fuint 39) v)=vpn_index n v.
Proof.
 move=> K. rewrite /index /vpn /vpn_index !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 unfold NBitsDef.extract.
 change (high (n*9+8-n*9+1) (low (n*9+8+1) (high 27 (low 39 (low 39 (low 39 v))))) =
   high (n*9+20-(n*9+12)+1) (low (n*9+20+1) v)).
 rewrite !(low_low _ (leqnn 39)).
 have L (i:nat) (B:i<=27):
  low i (high 27 (low 39 v))=high i (low (12+i) v).
 { have W:27<=size (low 39 v) by rewrite size_low.
   have Q:12+i<=39 by change (12+i<=12+27);rewrite leq_add2l.
   rewrite (@low_high _ _ _ B W) size_low.
   change (high i (low (12+i) (low 39 v))=high i (low (12+i) v)).
   by rewrite (low_low _ Q). }
 destruct K as [K|[K|K]];subst n.
 - rewrite (L 27 Logic.eq_refl). exact (high_high _ (Logic.eq_refl true:9<=27)).
 - rewrite (L 18 Logic.eq_refl). exact (high_high _ (Logic.eq_refl true:9<=18)).
 rewrite (L 9 Logic.eq_refl). exact (high_high _ (leqnn 9)).
Qed.
Lemma slice_root v :
 NBitsDef.extract 19 0 (C.fit (Fuint 64) v)=low 20 (ppn true v).
Proof.
 rewrite /ppn ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 change (high 20 (low 20 (low 64 v))=low 20 (high 44 (low 44 v))).
 have Id n y:high n (low n y)=low n y.
 { rewrite -{1}(size_low n y). exact (high_size _). }
 by rewrite !Id (low_low _ (Logic.eq_refl true:20<=64)) (low_low _ (Logic.eq_refl true:20<=44)).
Qed.
Lemma slice_child v :
 NBitsDef.extract 29 10 (C.fit (Fuint 64) v)=low 20 (ppn false v).
Proof.
 rewrite /ppn ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 change (high 20 (low 30 (low 64 v))=low 20 (high 44 (low 54 v))).
 have W:44<=size (low 54 v) by rewrite size_low.
 rewrite (@low_high (low 54 v) 20 44 (Logic.eq_refl true:20<=44) W) size_low.
 change (high 20 (low 30 (low 64 v))=high 20 (low 30 (low 54 v))).
 by rewrite (low_low _ (Logic.eq_refl true:30<=64)) (low_low _ (Logic.eq_refl true:30<=54)).
Qed.
Lemma expand p i:
 zext 32 (address (low 20 p) i)=ref_addr (physical p) i.
Proof.
 rewrite /ref_addr /TLBPageAddressShape.TLBPageAddressShape.address /address /physical /zext.
 by rewrite -!catA zeros_cats.
Qed.
Theorem root_fields value va :
 zext 32 (first value (C.fit (Fuint 39) va)) =
 ref_addr (physical (ppn true value)) (vpn_index 2 va).
Proof. by rewrite /first slice_root (displaced _ 2 (or_introl Logic.eq_refl)) expand. Qed.
Theorem next_fields value n va: n = 1 \/ n = 0 ->
 zext 32 (descend value n (C.fit (Fuint 39) va)) =
 ref_addr (physical (ppn false value)) (vpn_index n va).
Proof. move=> K. by rewrite /descend slice_child (displaced _ n (or_intror K)) expand. Qed.
Lemma cancel (a b c d:bits) n : size a=n -> size c=n -> a++b=c++d -> a=c /\ b=d.
Proof.
 move=> A D E. split.
 - have Q:=f_equal (low n) E. by rewrite (@low_size_cat _ _ _ A) (@low_size_cat _ _ _ D) in Q.
 have Q:=f_equal (@drop bool n) E. by rewrite (@drop_size_cat bool n a b A) (@drop_size_cat bool n c d D) in Q.
Qed.
Theorem inject p i q j :size p=44 -> size i=9 -> size q=44 -> size j=9 ->
 (ref_addr p i=ref_addr q j <-> p=q /\ i=j).
Proof.
 move=> P I Q J. split;last by move=> [-> ->].
 move=> E.
 have [_ H]:=cancel _ _ _ _ 3 (size_zeros 3) (size_zeros 3) E.
 have A:size (i++p)=53 by rewrite size_cat I P.
 have B:size (j++q)=53 by rewrite size_cat J Q.
 have [R _]:=cancel _ _ _ _ _ A B H.
 have [X Y]:=cancel _ _ _ _ _ I J R. exact (conj Y X).
Qed.
Lemma zero_fields p i : size p=44 -> size i=9 ->
 (zeros 64=ref_addr p i <-> zeros 44=p /\ zeros 9= i).
Proof.
 move=> P I. exact (inject _ _ _ _ (size_zeros 44) (size_zeros 9) P I).
Qed.
Lemma low_fields pp i p j: size pp = 20 -> size i=9 -> size p=44 -> size j=9 ->
 (zext 32 (address pp i)=ref_addr p j <-> zext 24 pp=p /\ i=j).
Proof.
 move=> B I P J.
 have X:zext 32 (address pp i)=ref_addr (zext 24 pp) i.
 { rewrite /ref_addr /TLBPageAddressShape.TLBPageAddressShape.address /address /zext.
   by rewrite -!catA zeros_cats. }
 have Q:size (zext 24 pp)=44 by rewrite size_zext B.
 rewrite X. exact (inject _ _ _ _ Q I P J).
Qed.
Print Assumptions root_fields.
Print Assumptions next_fields.
Print Assumptions inject.
Print Assumptions low_fields.
End TLBAddressFields.
