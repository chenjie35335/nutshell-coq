From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ParameterizedRFTransitionCone MscratchWriteOwnerZero.
Module UIntResetMuxZero.



Lemma value_zero_on_clear te store reset payload width literal:
 is_zero literal=true ->
 (is_zero(Store.acc reset store)=true ->is_zero(Store.acc payload store)=true) ->
 is_zero(firrtl.LoCircuit.LoCircuit.value(@Emux VarOrder.T(@Eref VarOrder.T reset)(@Econst VarOrder.T(Fuint width)literal)(@Eref VarOrder.T payload))store te)=true.
Proof.
 move=>Literal Payload. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 cbn[LoFirrtl.type_of_fexpr].
 case Reset:(is_zero(Store.acc reset store)).
 - have Zero:=Payload Reset.
   destruct(TE.vtyp payload te);try reflexivity;first[exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ Zero)|exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext _ _ Zero)].
 - destruct(TE.vtyp payload te);try reflexivity;
   apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext;exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ Literal).
Qed.
End UIntResetMuxZero.
Print Assumptions UIntResetMuxZero.value_zero_on_clear.
