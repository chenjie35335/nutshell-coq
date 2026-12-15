From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutProof Require ActualRegisterLane.
From NutTLBAddresses Require AddressBindings.
Module AddressCone.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending Store.acc TE.vtyp.
Section Actual.
Context {choices:LoFormalExpr.LoFormalExpr.invalid_choices}{phase:LoFormalExpr.LoFormalExpr.formal_phase}{te:TE.env}{store:Store.t}.
Lemma mux_zero sink guard lhs rhs:
 (if is_zero(Store.acc guard store )then is_zero(Store.acc rhs store )else is_zero(Store.acc lhs store ))=true ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::] te  store sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)) ->
 is_zero(Store.acc sink store )=true.
Proof.
 move=> Selected Node. have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 rewrite Value. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
 cbn [LoFirrtl.type_of_fexpr].
 destruct(TE.vtyp lhs te );destruct(TE.vtyp rhs te );try reflexivity;
 case Guard:(is_zero(Store.acc guard store ))in Selected|-*;
 first[exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ Selected)|exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext _ _ Selected)].
Qed.
Lemma ref_zero sink source:
 is_zero(Store.acc source store )=true ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::] te  store sink(@Eref VarOrder.T source) ->
 is_zero(Store.acc sink store )=true.
Proof.
 move=> Zero Node. have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref. exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ Zero).
Qed.
Lemma connection_zero sink source:
 is_zero(Store.acc source store )=true ->
 X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase[::] te  store sink(@Eref VarOrder.T source) ->
 is_zero(Store.acc sink store )=true.
Proof.
 move=> Zero[word[Value Sink]]. change(Some(Store.acc source store )=Some word)in Value.
 injection Value as Same. rewrite Sink -Same. exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ Zero).
Qed.
Context (nodes:forall sink body,List.In(@Snode VarOrder.T sink body)(LoCircuit.LoCircuit.pending lo_module_0_stmts)->LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::]te store sink body)
 (connections:forall sink body,List.In(@Sfcnct VarOrder.T sink body)(LoCircuit.LoCircuit.pending lo_module_0_stmts)->X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase[::]te store sink body).
Definition off (id:VarOrder.T):=is_zero(Store.acc id store)=true.
Lemma valid0: (off 9772%num \/ off 14701%num) -> off 8786%num.
Proof.
 move=> Condition.
 have[_ V]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ (nodes 14700%num (@Econst VarOrder.T (Fuint 1) [:: false]) (AddressBindings.AddressBindings.statement_by_index 4 Logic.eq_refl)) Logic.eq_refl.
 have Clear:off 14700%num by unfold off;rewrite V;reflexivity.
 refine(connection_zero 8786%num 10042%num _ (connections 8786%num (@Eref VarOrder.T (10042%num)) (AddressBindings.AddressBindings.statement_by_index 0 Logic.eq_refl))).
 refine(connection_zero 10042%num 10262%num _ (connections 10042%num (@Eref VarOrder.T (10262%num)) (AddressBindings.AddressBindings.statement_by_index 1 Logic.eq_refl))).
 refine(ref_zero 10262%num 14535%num _ (nodes 10262%num (@Eref VarOrder.T (14535%num)) (AddressBindings.AddressBindings.statement_by_index 2 Logic.eq_refl))).
 refine(mux_zero 14535%num 9772%num 14701%num 14700%num _ (nodes 14535%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14701%num)) (@Eref VarOrder.T (14700%num))) (AddressBindings.AddressBindings.statement_by_index 3 Logic.eq_refl))).
 destruct Condition as[Check|L].
 - unfold off in Check. rewrite Check. exact Clear.
 - case:(is_zero(Store.acc 9772%num store));[exact Clear|exact L].
Qed.
Lemma valid1: (off 9772%num \/ off 14707%num) -> off 8789%num.
Proof.
 move=> Condition.
 have[_ V]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ (nodes 14706%num (@Econst VarOrder.T (Fuint 1) [:: false]) (AddressBindings.AddressBindings.statement_by_index 56 Logic.eq_refl)) Logic.eq_refl.
 have Clear:off 14706%num by unfold off;rewrite V;reflexivity.
 refine(connection_zero 8789%num 10046%num _ (connections 8789%num (@Eref VarOrder.T (10046%num)) (AddressBindings.AddressBindings.statement_by_index 52 Logic.eq_refl))).
 refine(connection_zero 10046%num 10265%num _ (connections 10046%num (@Eref VarOrder.T (10265%num)) (AddressBindings.AddressBindings.statement_by_index 53 Logic.eq_refl))).
 refine(ref_zero 10265%num 14538%num _ (nodes 10265%num (@Eref VarOrder.T (14538%num)) (AddressBindings.AddressBindings.statement_by_index 54 Logic.eq_refl))).
 refine(mux_zero 14538%num 9772%num 14707%num 14706%num _ (nodes 14538%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14707%num)) (@Eref VarOrder.T (14706%num))) (AddressBindings.AddressBindings.statement_by_index 55 Logic.eq_refl))).
 destruct Condition as[Check|L].
 - unfold off in Check. rewrite Check. exact Clear.
 - case:(is_zero(Store.acc 9772%num store));[exact Clear|exact L].
Qed.
Lemma valid2: (off 9772%num \/ off 14713%num) -> off 8792%num.
Proof.
 move=> Condition.
 have[_ V]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ (nodes 14712%num (@Econst VarOrder.T (Fuint 1) [:: false]) (AddressBindings.AddressBindings.statement_by_index 108 Logic.eq_refl)) Logic.eq_refl.
 have Clear:off 14712%num by unfold off;rewrite V;reflexivity.
 refine(connection_zero 8792%num 10050%num _ (connections 8792%num (@Eref VarOrder.T (10050%num)) (AddressBindings.AddressBindings.statement_by_index 104 Logic.eq_refl))).
 refine(connection_zero 10050%num 10268%num _ (connections 10050%num (@Eref VarOrder.T (10268%num)) (AddressBindings.AddressBindings.statement_by_index 105 Logic.eq_refl))).
 refine(ref_zero 10268%num 14541%num _ (nodes 10268%num (@Eref VarOrder.T (14541%num)) (AddressBindings.AddressBindings.statement_by_index 106 Logic.eq_refl))).
 refine(mux_zero 14541%num 9772%num 14713%num 14712%num _ (nodes 14541%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14713%num)) (@Eref VarOrder.T (14712%num))) (AddressBindings.AddressBindings.statement_by_index 107 Logic.eq_refl))).
 destruct Condition as[Check|L].
 - unfold off in Check. rewrite Check. exact Clear.
 - case:(is_zero(Store.acc 9772%num store));[exact Clear|exact L].
Qed.
End Actual.
End AddressCone.
