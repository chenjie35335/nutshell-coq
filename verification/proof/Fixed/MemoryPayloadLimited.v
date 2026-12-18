From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot
  MemoryDataRequest MemoryDataAddressTypes.
From NutFixed Require Import MemoryDataAddressReference MemoryDataAddress MemoryDataAddressRoute.
From NutFixed Require Import ForwardNodes MemoryPayloadAddress.
From NutFixed Require Import MemoryPayloadBlend.
From NutFixed Require Import MemoryPayloadPhysical.
Module MemoryPayloadLimited.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 MemoryPayloadBlend MemoryPayloadPhysical.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma conjunction (x y u v:bits):size x=size y ->
 andB (x++u) (y++v)=andB x y++andB u v.
Proof.
 elim:x y=>[|a x IH] [|b y] H;try discriminate;first reflexivity.
 cbn [cat]. by rewrite !andB_cons (IH y (Nat.succ_inj _ _ H)).
Qed.
Lemma union (x y u v:bits):size x=size y ->
 orB (x++u) (y++v)=orB x y++orB u v.
Proof.
 elim:x y=>[|a x IH] [|b y] H;try discriminate;first reflexivity.
 cbn [cat]. by rewrite !orB_cons (IH y (Nat.succ_inj _ _ H)).
Qed.
Lemma masked n x m:size x=44+n ->size m=44 ->
 C.fit (Fuint (44+n)) (andB x (zext n m))=zext n (andB (low 44 x) m).
Proof.
 move=> X M.
 have W:size (andB x (zext n m))=44+n by rewrite size_andB size_zext M X maxnn.
 rewrite (fit_at_width _ _ W) -{1}(@cat_low_high x 44 n (Logic.eq_sym X)).
 rewrite /zext (conjunction (low 44 x) m (high n x) (zeros n) ltac:(by rewrite size_low M)).
 have E:=andB0 (high n x). by rewrite size_high in E;rewrite E.
Qed.
Definition field level pte va:=
 let page:=op 56 Bcat 44 12 (extract 53 10 pte) (extract 11 0 va) in
 orB (andB (low 44 page) (C.fit (Fuint 44) (invB (mask level))))
     (andB (low 44 va) (mask level)).
Lemma mask_size level:size (mask level)=44.
Proof. rewrite /mask. by case:(_==_);last case:(_==_). Qed.
Lemma field_size level pte va:size (field level pte va)=44.
Proof. by rewrite /field size_orB !size_andB !size_low fit_uint_low size_low mask_size. Qed.
Theorem restricted level pte va:size va=64 ->
 physical level pte va=zext 20 (field level pte va).
Proof.
 move=> VA.
 pose m:=mask level. pose b:=C.fit (Fuint 44) (invB m).
 pose p:=op 56 Bcat 44 12 (extract 53 10 pte) (extract 11 0 va).
 have M:size m=44:=mask_size _.
 have B:size b=44 by rewrite /b fit_uint_low size_low.
 have P:size p=56 by rewrite /p /op fit_uint_low size_low.
 change (C.fit (Fuint 64) (orB
    (zext 8 (C.fit (Fuint 56) (andB (zext 0 p) (zext 12 b))))
    (zext 0 (C.fit (Fuint 64) (andB (zext 0 va) (zext 20 m)))))=
    zext 20 (field level pte va)).
 rewrite !zext0 (masked 12 p b P B) (masked 20 va m VA M) zext_zext.
 have W:size (andB (low 44 p) b)=size (andB (low 44 va) m)
   by rewrite !size_andB !size_low M B.
 change (C.fit (Fuint 64)
   (orB (andB (low 44 p) b++zeros 20) (andB (low 44 va) m++zeros 20))=zext 20 (field level pte va)).
 rewrite (union _ _ _ _ W).
 change (C.fit (Fuint 64) (zext 20 (field level pte va))=zext 20 (field level pte va)).
 apply fit_at_width. by rewrite size_zext field_size.
Qed.
Theorem upper level pte va:size va=64 ->high 20 (physical level pte va)=zeros 20.
Proof. move=> VA. rewrite (restricted _ _ _ VA) /zext. exact (@high_size_cat _ _ _ (size_zeros _)). Qed.
Definition identity level pte va:Prop:=
 is_zero (extract 38 38 va)=true /\ field level pte va=zext 5 (low 39 va).
Lemma sign va:MemoryPayloadAddress.report va=
 low 39 va++(if is_zero (extract 38 38 va) then zeros 25 else ones 25).
Proof.
 rewrite /MemoryPayloadAddress.report /MemoryDataAddressRoute.MemoryDataAddressRoute.address_format
    (fit_uint_low 39) MemoryCanonicalAddress39.sign_low39.
 apply fit_at_width. rewrite size_cat size_low. by case:(is_zero _).
Qed.
Theorem equivalent level pte va:size va=64 ->
 (MemoryPayloadAddress.report va=physical level pte va <-> identity level pte va).
Proof.
 move=> W. rewrite sign (restricted _ _ _ W) /identity.
 case B:(is_zero (extract 38 38 va)).
 - have Eq:low 39 va++zeros 25=zext 20 (zext 5 (low 39 va)).
   { by rewrite zext_zext. }
   rewrite Eq. split.
   + move=> E. split;first reflexivity.
     have T:=f_equal (low 44) E.
     rewrite /zext (@low_size_cat 44 (low 39 va++zeros 5) (zeros 20) ltac:(by rewrite size_cat size_low size_zeros))
       (@low_size_cat 44 _ (zeros 20) (field_size level pte va)) in T.
     exact (Logic.eq_sym T).
   by move=> [_ ->].
 split;last by move=> [H _].
 move=> E.
 have H:=f_equal (high 20) E.
 have Eq:low 39 va++ones 25=(low 39 va++ones 5)++ones 20 by rewrite -catA.
 rewrite Eq /zext (@high_size_cat _ _ _ (size_ones _)) (@high_size_cat _ _ _ (size_zeros _)) in H.
 discriminate H.
Qed.
Print Assumptions equivalent.

End MemoryPayloadLimited.
