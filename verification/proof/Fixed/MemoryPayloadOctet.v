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
From NutFixed Require Import MemoryPayloadPhysical MemoryPayloadDestination.
From NutFixed Require Import MemoryPayloadRepack.
From NutFixed Require Import MemoryPayloadCandidate.
Module MemoryPayloadOctet.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.CSRRead MemoryDataAddressReference.MemoryDataAddressReference MemoryPayloadBlend
 MemoryPayloadDestination MemoryPayloadCandidate MemoryPayloadPhysical.
Local Notation atv:=ForwardNodes.CSRRead.ref.
Definition taps source via x flags y j:=
 [&& hit via (atv source),hit x (atv via),hit flags (cut 7 0 x),hit y (atv flags) & hit j (atv y)].
Definition shape r:=let p:=port r in let n:=off r in let special:=translated r==62688%num in
 [&& taps 11606%num 70834%num (p 77%num) (p 131%num) (p 74%num) (n 164%num),
 taps 11607%num 70855%num (p 91%num) (p (if special then 152%num else 151%num)) (p 88%num) (n 176%num) &
 taps 11608%num 70874%num (p 104%num) (p (if special then 171%num else 169%num)) (p 101%num) (n 188%num)].
Lemma table:all shape (st++ld).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base.
Definition octet word:=extract 7 0 (C.fit (Fuint 64) word).
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma read_flags source via x flags y j:taps source via x flags y j ->
 check_wire S.table S.base source 64 ->Store.acc j s=octet (Store.acc source s).
Proof.
 move=> /andP[A /andP[B /andP[D /andP[E G]]]] W.
 have TS:=wire snap _ _ W.
 have [TV VV]:=ForwardNodes.CSRRead.read snap _ _ A Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref value_ref in VV.
 cbn [ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TV,VV.
 rewrite TS in TV VV.
 have [TX VX]:=ForwardNodes.CSRRead.read snap _ _ B Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref value_ref in VX.
 cbn [ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TX,VX.
 rewrite TV in TX VX.
 have [TF VF]:=ForwardNodes.CSRRead.read snap _ _ D Logic.eq_refl.
 cbn [cut ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TF,VF.
 change (TE.vtyp flags te=Fuint 8) in TF.
 change (Store.acc flags s=C.fit (Fuint 8) (extract 7 0 (Store.acc x s))) in VF.
 have [TY VY]:=ForwardNodes.CSRRead.read snap _ _ E Logic.eq_refl.
 have [_ VJ]:=ForwardNodes.CSRRead.read snap _ _ G Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref !value_ref in VY VJ.
 cbn [ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TY,VY,VJ.
 rewrite TF in TY VY.
 by rewrite VJ TY VY VF VX VV !fit_idempotent (fit_at_width _ _ (size_extract 7 0 _)).
Qed.
Theorem actual r:List.In r (st++ld) ->
 Store.acc (off r 164%num) s=octet (Store.acc 11606%num s) /\
 Store.acc (off r 176%num) s=octet (Store.acc 11607%num s) /\
 Store.acc (off r 188%num) s=octet (Store.acc 11608%num s).
Proof.
 move=> In. have /andP[A /andP[B D]]:=N.all_list_member _ _ _ _ table In.
 have /andP[X /andP[Y Z]]:=MemoryPayloadCandidate.words.
 exact (conj (read_flags _ _ _ _ _ _ A X)
   (conj (read_flags _ _ _ _ _ _ B Y) (read_flags _ _ _ _ _ _ D Z))).
Qed.
End Runtime.
Print Assumptions actual.
End MemoryPayloadOctet.
