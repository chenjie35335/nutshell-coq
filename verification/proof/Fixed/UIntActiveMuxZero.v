From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ParameterizedRFTransitionCone MscratchWriteOwnerZero.
Module UIntActiveMuxZero.
Lemma value_zero_on_set te store selector payload width literal:
 is_zero literal=true ->is_zero(Store.acc selector store)=false ->
 is_zero(LoCircuit.LoCircuit.value(@Emux VarOrder.T(@Eref VarOrder.T selector)(@Econst VarOrder.T(Fuint width)literal)(@Eref VarOrder.T payload))store te)=true.
Proof.
 move=> Literal Selected.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal
 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
 cbn[LoFirrtl.type_of_fexpr]. rewrite Selected.
 destruct(TE.vtyp payload te);try reflexivity.
 apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext.
 exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ Literal).
Qed.
Print Assumptions value_zero_on_set.
End UIntActiveMuxZero.
