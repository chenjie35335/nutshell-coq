From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require MemoryQueueResetRouteBindings ActualReferenceReset MemoryQueueHistory NutCoreValidIfEdgeTypes ReferenceRFSharedTypeCertificates.
Module MemoryQueueResetRoute.
Local Opaque TE.vtyp NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma fitted_zero word :is_zero word=true ->is_zero(LoCircuit.LoCircuit.fit(Fuint 1)word)=true.
Proof.
 intros Zero. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (is_zero_zeros Zero) low_zeros.
 exact(zeros_is_zero 1).
Qed.
Ltac member:=apply MemoryQueueResetRouteBindings.MemoryQueueResetRouteBindings.control_equation_pending;cbn[MemoryQueueResetRouteBindings.MemoryQueueResetRouteBindings.control_equation_statements List.In];tauto.
Ltac reference_member:=apply ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_pending;cbn[ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma field_type id typ : List.In(id,typ)MemoryQueueResetRouteBindings.MemoryQueueResetRouteBindings.fields ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 intros Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=MemoryQueueResetRouteBindings.MemoryQueueResetRouteBindings.canonical_fields. unfold MemoryQueueResetRouteBindings.MemoryQueueResetRouteBindings.checked_fields in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Ltac typ:=apply field_type;cbn[MemoryQueueResetRouteBindings.MemoryQueueResetRouteBindings.fields List.In];tauto.
Lemma reference_raw_fit :Store.acc 8604%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have A:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8604%num 7922%num 1 ltac:(reference_member)(ActualReferenceReset.ActualReferenceReset.type_8604 view).
 have B:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7922%num 1297%num 1 ltac:(reference_member)(ActualReferenceReset.ActualReferenceReset.type_7922 view).
 have C:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1297%num 2%num 1 ltac:(reference_member)(ActualReferenceReset.ActualReferenceReset.type_1297 view).
 by rewrite A B C !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Theorem queue_reset_raw_fit q :
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.reset_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct q.
 - have A:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 9295%num 8839%num 1 ltac:(member)ltac:(typ).
   have B:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8839%num 8604%num 1 ltac:(member)ltac:(typ).
   change(Store.acc 9295%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
   by rewrite A B reference_raw_fit !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 - have A:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 9212%num 8827%num 1 ltac:(member)ltac:(typ).
   have B:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8827%num 8604%num 1 ltac:(member)ltac:(typ).
   change(Store.acc 9212%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
   by rewrite A B reference_raw_fit !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Theorem global_reset_clear q :is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.reset_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof. intros Zero. rewrite queue_reset_raw_fit. exact(fitted_zero _ Zero). Qed.
Theorem normal_clear q :is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=true.
Proof. exact(global_reset_clear q). Qed.
End Actual.
Print Assumptions queue_reset_raw_fit.
Print Assumptions normal_clear.
End MemoryQueueResetRoute.
