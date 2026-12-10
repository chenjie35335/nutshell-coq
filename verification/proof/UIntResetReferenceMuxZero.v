From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require ParameterizedRFTransitionCone MscratchWriteOwnerZero.
Module UIntResetReferenceMuxZero.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module W:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Lemma value_zero_on_clear te store reset seed payload:
 is_zero(Store.acc seed store)=true ->
 (is_zero(Store.acc reset store)=true ->is_zero(Store.acc payload store)=true) ->
 is_zero(C.value(@Emux VarOrder.T(@Eref VarOrder.T reset)(@Eref VarOrder.T seed)(@Eref VarOrder.T payload))store te)=true.
Proof.
 move=>Seed Payload. rewrite P.value_mux !P.value_ref. cbn[LoFirrtl.type_of_fexpr].
 case Reset:(is_zero(Store.acc reset store)).
 - have Zero:=Payload Reset.
   destruct(TE.vtyp seed te), (TE.vtyp payload te);try reflexivity;first[exact(W.zero_zext _ _ Zero)|exact(W.zero_sext _ _ Zero)].
 - destruct(TE.vtyp seed te), (TE.vtyp payload te);try reflexivity;first[exact(W.zero_zext _ _ Seed)|exact(W.zero_sext _ _ Seed)].
Qed.
End UIntResetReferenceMuxZero.
Print Assumptions UIntResetReferenceMuxZero.value_zero_on_clear.
