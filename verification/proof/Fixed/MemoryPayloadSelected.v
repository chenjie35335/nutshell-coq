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
From NutFixed Require Import MemoryPayloadPick MemoryPayloadHeight.
Module MemoryPayloadSelected.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.CSRRead MemoryDataAddressReference.MemoryDataAddressReference MemoryPayloadBlend
 MemoryPayloadDestination MemoryPayloadCandidate MemoryPayloadPhysical MemoryPayloadHeight MemoryPayloadPick.
Local Notation atv:=ForwardNodes.CSRRead.ref.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base.
Lemma one_hot r s q2 q1 q0:Store.acc (off r 55%num) s=observed r s ->
 Store.acc (off r 55%num) s<>from_nat 2 3 ->
 C.fit (Fuint 64) (entry r s q2 q1 q0)=C.fit (Fuint 64) (picked (Store.acc (off r 55%num) s) q2 q1 q0).
Proof.
 move=> Eq. rewrite /entry Eq /observed /choose.
 case:(kept s (off r 162%num) (port r 69%num) (port r 71%num));
 case:(kept s (off r 166%num) (off r 169%num) (off r 171%num));
 case:(kept s (off r 178%num) (off r 181%num) (off r 183%num))=> Valid.
 all: first [exact (False_rect _ (Valid Logic.eq_refl)) | exact (fit_idempotent _ _)].
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem actual r:List.In r (st++ld) ->
 Store.acc (off r 55%num) s<>from_nat 2 3 ->
 Store.acc (off r 157%num) s=C.fit (Fuint 64) (picked (Store.acc (off r 55%num) s)
   (Store.acc 11606%num s) (Store.acc 11607%num s) (Store.acc 11608%num s)).
Proof.
 move=> In OK.
 have [TY Eq]:=MemoryPayloadPick.selected snap r In OK.
 have /andP[_ /andP[_ /andP[D E]]]:=N.all_list_member _ _ _ _ twins In.
 have [_ VD]:=ForwardNodes.CSRRead.read snap _ _ D Logic.eq_refl.
 have [TE VE]:=ForwardNodes.CSRRead.read snap _ _ E Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref !value_ref in VD VE.
 cbn [ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in VD,VE,TE.
 rewrite TY in TE VE.
 rewrite VD TE VE Eq fit_idempotent.
 exact (one_hot _ _ _ _ _ (MemoryPayloadHeight.actual snap r In) OK).
Qed.
End Runtime.
Print Assumptions actual.
End MemoryPayloadSelected.
