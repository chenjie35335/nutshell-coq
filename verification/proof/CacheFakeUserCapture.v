From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require CacheFakeUserBindings EffectiveWriteIntent UIntForwardingFacts.
Module CacheFakeUserCapture.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids TE.vtyp.
Ltac pending := apply CacheFakeUserBindings.CacheFakeUserBindings.control_equation_pending;cbn[CacheFakeUserBindings.CacheFakeUserBindings.control_equation_statements List.In];tauto.
Ltac field := apply CacheFakeUserBindings.CacheFakeUserBindings.field_type;cbn[CacheFakeUserBindings.CacheFakeUserBindings.typed_fields List.In];tauto.
Theorem actual_capture {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 5565%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 87)(if is_zero(Store.acc 5630%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 5565%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 144%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have Eq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5564%num(@Emux VarOrder.T(@Eref VarOrder.T 5630%num)(@Eref VarOrder.T 144%num)(@Eref VarOrder.T 5565%num))ltac:(pending).
 have [_ NodeValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 5564%num _ Eq(erefl true).
 have DataType:TE.vtyp 144%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 87 by field.
 have OldType:TE.vtyp 5565%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 87 by field.
 cbn[LoFirrtl.type_of_fexpr]in NodeValue. rewrite DataType OldType in NodeValue.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in NodeValue.
 cbn[LoFirrtl.type_of_fexpr]in NodeValue. rewrite DataType OldType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in NodeValue.
 have [word[Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view 5565%num 87 158%num
 CacheFakeUserBindings.CacheFakeUserBindings.data_decl_prefix CacheFakeUserBindings.CacheFakeUserBindings.data_decl_suffix CacheFakeUserBindings.CacheFakeUserBindings.data_drive_prefix CacheFakeUserBindings.CacheFakeUserBindings.data_drive_suffix CacheFakeUserBindings.CacheFakeUserBindings.data_driver_body
 CacheFakeUserBindings.CacheFakeUserBindings.data_decl_split CacheFakeUserBindings.CacheFakeUserBindings.data_drive_split CacheFakeUserBindings.CacheFakeUserBindings.data_reg_member CacheFakeUserBindings.CacheFakeUserBindings.data_decl_before CacheFakeUserBindings.CacheFakeUserBindings.data_decl_after CacheFakeUserBindings.CacheFakeUserBindings.data_drive_after.
 change(Some(Store.acc 5564%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=Some word)in Value.
 have Equal:=Some_inj Value. subst word.
 rewrite Nat.max_id maxnn subnn !zext0 in NodeValue.
 change(Store.acc 5564%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 87)(if ~~is_zero(Store.acc 5630%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 144%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 5565%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in NodeValue.
 rewrite Next NodeValue. destruct(is_zero(Store.acc 5630%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));cbn[negb];rewrite ?zext0 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent;reflexivity.
Qed.
Print Assumptions actual_capture.
End CacheFakeUserCapture.
