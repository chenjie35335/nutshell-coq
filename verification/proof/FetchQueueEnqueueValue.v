From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require FetchQueueControl QueuePacketWriteSemantics.
From NutProof Require LoExpressionFacts.
Module FetchQueueEnqueueValue.
Theorem actual_enqueue {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) head tail maybe valid ready flush:
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(FetchQueueControl.FetchQueueControl.frontier head tail maybe valid ready flush) ->
 Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid].
Proof. intro Frontier.
 have [LT LV]:=(proj1(List.Forall_forall _ _)Frontier)(46587%num,(Fuint 1,[::~~FetchQueueRingAlgebra.FetchQueueRingAlgebra.full head tail maybe]))ltac:(cbn[FetchQueueControl.FetchQueueControl.frontier List.In];tauto).
 have [RT RV]:=(proj1(List.Forall_forall _ _)Frontier)(46398%num,(Fuint 1,[::valid]))ltac:(cbn[FetchQueueControl.FetchQueueControl.frontier List.In];tauto).
 have E0:ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)lo_module_0_stmt_13775.
 { exact((proj1(List.Forall_forall _ _)(FetchQueueControl.FetchQueueControl.equations view))lo_module_0_stmt_13775 ltac:(cbn[FetchQueueControl.FetchQueueControl.nodes List.In];tauto)). }
 have E1:ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)lo_module_0_stmt_13975.
 { exact((proj1(List.Forall_forall _ _)(FetchQueueControl.FetchQueueControl.equations view))lo_module_0_stmt_13975 ltac:(cbn[FetchQueueControl.FetchQueueControl.nodes List.In];tauto)). }
 have [Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 48260%num _ E0(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in Typ. cbn[LoFirrtl.type_of_fexpr]in Value.
 cbn in LT,RT,LV,RV. rewrite LT RT in Typ. rewrite LT RT in Value.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref LV RV in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LT RT in Value.
 have Bit:Store.acc 48260%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid].
 { rewrite Value. unfold FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue. destruct valid;destruct(FetchQueueRingAlgebra.FetchQueueRingAlgebra.full head tail maybe);reflexivity. }
 have [_ Alias]:=QueuePacketWriteSemantics.QueuePacketWriteSemantics.ref_node choices phase [::] _ _ 48096%num 48260%num 1 Typ E1.
 rewrite Alias Bit. reflexivity.
Qed.
Print Assumptions actual_enqueue.
End FetchQueueEnqueueValue.
