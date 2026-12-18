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
From NutFixed Require Import MemoryPayloadLimited.
Module MemoryPayloadSuperpage.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 MemoryPayloadBlend MemoryPayloadPhysical MemoryPayloadLimited.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition offset level:=if level==from_nat 2 2 then 18 else if level==from_nat 2 1 then 9 else 0.
Definition assembled pte va:=low 44 (op 56 Bcat 44 12 (extract 53 10 pte) (extract 11 0 va)).
Definition remaining level:=44-offset level.
Lemma split_mask level:
 mask level=ones (offset level)++zeros (remaining level) /\
 C.fit (Fuint 44) (invB (mask level))=zeros (offset level)++ones (remaining level) /\
 offset level+remaining level=44 /\ offset level<=39.
Proof.
 rewrite /remaining /offset /mask. case:(_==_);last case:(_==_). all: repeat split;reflexivity.
Qed.
Lemma combine k n p v:size p=k+n ->size v=k+n ->
 orB (andB p (zeros k++ones n)) (andB v (ones k++zeros n))=low k v++high n p.
Proof.
 move=> P V.
 rewrite -{1}(@cat_low_high p k n (Logic.eq_sym P)) -{1}(@cat_low_high v k n (Logic.eq_sym V)).
 have A:=andB0 (low k p). have B:=andB1 (high n p).
 have D:=andB1 (low k v). have E:=andB0 (high n v).
 rewrite size_low in A. rewrite size_high in B. rewrite size_low in D. rewrite size_high in E.
 rewrite (conjunction (low k p) (zeros k) _ _ ltac:(by rewrite size_low size_zeros))
   (conjunction (low k v) (ones k) _ _ ltac:(by rewrite size_low size_ones)) A B D E.
 have L:=or0B (low k v). have R:=orB0 (high n p).
 rewrite size_low in L. rewrite size_high in R.
 by rewrite (union (zeros k) (low k v) _ _ ltac:(by rewrite size_zeros size_low)) L R.
Qed.
Lemma splice level pte va:field level pte va=
 low (offset level) va ++high (remaining level) (assembled pte va).
Proof.
 have [M [N [Sum Small]]]:=split_mask level.
 change (orB (andB (assembled pte va) (C.fit (Fuint 44) (invB (mask level))))
  (andB (low 44 va) (mask level))=low (offset level) va ++high (remaining level) (assembled pte va)).
 rewrite N M (combine (offset level) (remaining level) (assembled pte va) (low 44 va)
    ltac:(by rewrite /assembled size_low Sum) ltac:(by rewrite size_low Sum)).
 have K:offset level<=44:=leq_trans Small (Logic.eq_refl true:39<=44).
 by rewrite (low_low _ K).
Qed.
Definition matches level pte va:Prop:=
 is_zero (extract 38 38 va)=true /\
 high (remaining level) (assembled pte va)=high (remaining level) (zext 5 (low 39 va)).
Theorem relevant level pte va:identity level pte va <->matches level pte va.
Proof.
 have [_ [_ [Sum Small]]]:=split_mask level.
 pose x:=zext 5 (low 39 va).
 have X:size x=offset level+remaining level by rewrite /x size_zext size_low Sum.
 have L:low (offset level) x=low (offset level) va.
 { have W:low 39 x=low 39 va by rewrite /x /zext (@low_size_cat _ _ _ (size_low 39 va)).
   by rewrite -(low_low x Small) W (low_low _ Small). }
 have Cut:=@cat_low_high x _ _ (Logic.eq_sym X). rewrite L in Cut.
 rewrite /identity /matches splice.
 split;move=> [Sign Agree];split;try exact Sign.
 - have H:=f_equal (high (remaining level)) Agree.
   by rewrite (@high_size_cat _ _ _ (size_high _ _)) in H.
 rewrite Agree. exact Cut.
Qed.
Definition small_page:=zeros 12++[::true]++zeros 51.
Definition flags:=ones 8++zeros 56.
Lemma superpage_offset:
 physical (from_nat 2 1) flags small_page=zeros 64 /\
 MemoryPayloadAddress.report small_page=small_page /\ small_page<>zeros 64.
Proof. vm_compute. split;first reflexivity. split;first reflexivity. discriminate. Qed.
Print Assumptions relevant.
Print Assumptions superpage_offset.
End MemoryPayloadSuperpage.
