From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel FastLoSegments NutCoreSegmentCertificates LoExpressionFacts.
From NutProof Require DUTMemoryArbiterSourceBindings DUTMemoryArbiterStateBindings DUTMemoryBackendCacheResponse.
Module DUTMemoryArbiterSourceTransition.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply DUTMemoryArbiterSourceBindings.DUTMemoryArbiterSourceBindings.control_equation_pending;cbn[DUTMemoryArbiterSourceBindings.DUTMemoryArbiterSourceBindings.control_equation_statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma type_chosen:TE.vtyp 7258%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryArbiterSourceBindings.DUTMemoryArbiterSourceBindings.initial_7258.
 - exact DUTMemoryArbiterSourceBindings.DUTMemoryArbiterSourceBindings.frame_7258. Qed.
Definition source_value store := if is_zero(Store.acc 7245%num store) then Store.acc 7196%num store else if is_zero(Store.acc 7257%num store)then Store.acc 7196%num store else Store.acc 7258%num store.
Theorem actual_source_value :
 TE.vtyp 7195%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 Store.acc 7195%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 2)(source_value(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have T7196:=DUTMemoryBackendCacheResponse.DUTMemoryBackendCacheResponse.type_7196 view.
 have N7246:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7246%num (@Emux VarOrder.T(@Eref VarOrder.T 7257%num)(@Eref VarOrder.T 7258%num)(@Eref VarOrder.T 7196%num))ltac:(member).
 have T7246:=proj1 N7246. cbn[LoFirrtl.type_of_fexpr]in T7246. rewrite type_chosen T7196 in T7246.
 have [_ A7246]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N7246 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in A7246. cbn[LoFirrtl.type_of_fexpr]in A7246. rewrite type_chosen T7196 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in A7246.
 rewrite ?zext0 in A7246.
 change(Store.acc 7246%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 2)(if ~~is_zero(Store.acc 7257%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 7258%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 7196%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in A7246.
 have N7195:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7195%num (@Emux VarOrder.T(@Eref VarOrder.T 7245%num)(@Eref VarOrder.T 7246%num)(@Eref VarOrder.T 7196%num))ltac:(member).
 have T7195:=proj1 N7195. cbn[LoFirrtl.type_of_fexpr]in T7195. rewrite T7246 T7196 in T7195.
 have [_ A7195]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N7195 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in A7195. cbn[LoFirrtl.type_of_fexpr]in A7195. rewrite T7246 T7196 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in A7195.
 rewrite ?zext0 in A7195.
 change(Store.acc 7195%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 2)(if ~~is_zero(Store.acc 7245%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 7246%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 7196%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in A7195.
 split;first exact T7195.
 rewrite A7195 A7246 /source_value.
 destruct(is_zero(Store.acc 7245%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 destruct(is_zero(Store.acc 7257%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
Qed.
Theorem next_source :
 Store.acc 7196%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 271%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then LoCircuit.LoCircuit.fit(Fuint 2)(source_value(ActualRegisterLane.ActualRegisterLane.lane_store view))else [::false;false].
Proof.
 have [Typ Value]:=actual_source_value.
 have [word [Eval Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view 7196%num 2 272%num
 (DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.decl_prefix DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.ArbiterSource)(DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.decl_suffix DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.ArbiterSource)(DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.drive_prefix DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.ArbiterSource)(DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.drive_suffix DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.ArbiterSource)(DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.drive_body DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.ArbiterSource)
 (DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.decl_split DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.ArbiterSource)(DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.drive_split DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.ArbiterSource)(DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.reg_member DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.ArbiterSource)(DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.decl_before DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.ArbiterSource)(DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.decl_after DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.ArbiterSource)(DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.drive_after DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.ArbiterSource).
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.drive_body DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.ArbiterSource)choices phase [::](LoFormalExpr.LoFormalExpr.ConnectionBody 7196%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Logic.eq_refl)in Eval.
 unfold DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.drive_body,DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.next_node in Eval.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Eval. cbn[LoFirrtl.type_of_fexpr]in Eval. rewrite Typ !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Eval.
 rewrite ?zext0 in Eval.
 change(Some(if ~~is_zero(Store.acc 271%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then [::false;false]else Store.acc 7195%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=Some word)in Eval.
 have Equal:=Some_inj Eval. rewrite -Equal in Next. rewrite Next Value.
 destruct(is_zero(Store.acc 271%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _). reflexivity.
Qed.
End Actual.
Print Assumptions actual_source_value.
Print Assumptions next_source.
End DUTMemoryArbiterSourceTransition.
