From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require FetchUserRelayBindings EffectiveWriteIntent UIntForwardingFacts.
Module FetchUserRelayCapture.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids TE.vtyp.
Ltac pending := apply FetchUserRelayBindings.FetchUserRelayBindings.control_equation_pending;cbn[FetchUserRelayBindings.FetchUserRelayBindings.control_equation_statements List.In];tauto.
Ltac field := apply FetchUserRelayBindings.FetchUserRelayBindings.field_type;cbn[FetchUserRelayBindings.FetchUserRelayBindings.typed_fields List.In];tauto.
Theorem actual_capture {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 5697%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 87)(if is_zero(Store.acc 5860%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 5697%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 192%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have Eq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5696%num(@Emux VarOrder.T(@Eref VarOrder.T 5860%num)(@Eref VarOrder.T 192%num)(@Eref VarOrder.T 5697%num))ltac:(pending).
 have [_ NodeValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 5696%num _ Eq(erefl true).
 have DataType:TE.vtyp 192%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 87 by field.
 have OldType:TE.vtyp 5697%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 87 by field.
 cbn[LoFirrtl.type_of_fexpr]in NodeValue. rewrite DataType OldType in NodeValue.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in NodeValue.
 cbn[LoFirrtl.type_of_fexpr]in NodeValue. rewrite DataType OldType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in NodeValue.
 have [word[Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view 5697%num 87 206%num
 FetchUserRelayBindings.FetchUserRelayBindings.data_decl_prefix FetchUserRelayBindings.FetchUserRelayBindings.data_decl_suffix FetchUserRelayBindings.FetchUserRelayBindings.data_drive_prefix FetchUserRelayBindings.FetchUserRelayBindings.data_drive_suffix FetchUserRelayBindings.FetchUserRelayBindings.data_driver_body
 FetchUserRelayBindings.FetchUserRelayBindings.data_decl_split FetchUserRelayBindings.FetchUserRelayBindings.data_drive_split FetchUserRelayBindings.FetchUserRelayBindings.data_reg_member FetchUserRelayBindings.FetchUserRelayBindings.data_decl_before FetchUserRelayBindings.FetchUserRelayBindings.data_decl_after FetchUserRelayBindings.FetchUserRelayBindings.data_drive_after.
 change(Some(Store.acc 5696%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=Some word)in Value.
 have Equal:=Some_inj Value. subst word.
 rewrite Nat.max_id maxnn subnn !zext0 in NodeValue.
 change(Store.acc 5696%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 87)(if ~~is_zero(Store.acc 5860%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 192%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 5697%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in NodeValue.
 rewrite Next NodeValue. destruct(is_zero(Store.acc 5860%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));cbn[negb];rewrite ?zext0 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent;reflexivity.
Qed.
Print Assumptions actual_capture.
End FetchUserRelayCapture.
