From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ParameterizedRFTransitionCone MscratchWriteOwnerZero.
Module UIntResetMuxZero.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module W:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Lemma value_zero_on_clear te store reset payload width literal:
 is_zero literal=true ->
 (is_zero(Store.acc reset store)=true ->is_zero(Store.acc payload store)=true) ->
 is_zero(C.value(@Emux VarOrder.T(@Eref VarOrder.T reset)(@Econst VarOrder.T(Fuint width)literal)(@Eref VarOrder.T payload))store te)=true.
Proof.
 move=>Literal Payload. rewrite P.value_mux !P.value_ref P.value_literal.
 cbn[LoFirrtl.type_of_fexpr].
 case Reset:(is_zero(Store.acc reset store)).
 - have Zero:=Payload Reset.
   destruct(TE.vtyp payload te);try reflexivity;first[exact(W.zero_zext _ _ Zero)|exact(W.zero_sext _ _ Zero)].
 - destruct(TE.vtyp payload te);try reflexivity;
   apply W.zero_zext;exact(W.zero_zext _ _ Literal).
Qed.
End UIntResetMuxZero.
Print Assumptions UIntResetMuxZero.value_zero_on_clear.
