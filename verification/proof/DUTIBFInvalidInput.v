From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require DUTIBFControlFields UIntHeadZero UIntForwardingFacts ReferenceImmediateMuxSemantics DUTFrontendAssumeDisabled.
Module DUTIBFInvalidInput.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids TE.vtyp.
Theorem no_output {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof. intro Input.
 have LeftType:=DUTIBFControlFields.DUTIBFControlFields.field_type view 46570%num(Fuint 1)(or_intror(or_introl(erefl _))).
 have Eq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (77,104)51301%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 46570%num)(@Eref VarOrder.T 51319%num))(erefl _)(erefl true).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 51301%num _ Eq(erefl true).
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LeftType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Input in Value.
 have Zero:head false(Store.acc 51301%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { rewrite Value. apply UIntHeadZero.UIntHeadZero.head_fit. exact(UIntHeadZero.UIntHeadZero.left_zero_and _ _). }
 have Output:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46226%num 51301%num 1 (DUTIBFControlFields.DUTIBFControlFields.connection_pending 9979 46226%num 51301%num(or_intror(or_intror(or_introl(erefl _))))) (DUTIBFControlFields.DUTIBFControlFields.field_type view 46226%num(Fuint 1)(or_intror(or_intror(or_introl(erefl _))))).
 rewrite Output UIntForwardingFacts.UIntForwardingFacts.fit_one_head Zero. reflexivity.
Qed.
Theorem original_invalid_input {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] -> lo_assume_frontend_assume_100 choices phase states.
Proof. intro Input. apply(DUTFrontendAssumeDisabled.DUTFrontendAssumeDisabled.original_disabled view). left. exact(no_output view Input). Qed.
Print Assumptions original_invalid_input.
End DUTIBFInvalidInput.
