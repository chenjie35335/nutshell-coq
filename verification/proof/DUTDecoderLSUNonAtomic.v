From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import OriginalX0Assertion DUTFunctionFUDomainLane0 DUTFunctionFUDomainLane1
 DUTLSUAtomicSelectorDisabled DUTQueueFunctionDecoderRoute DUTQueueFUDecoderRoute.
Module DUTDecoderLSUNonAtomic.
Definition default_row := DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.Build_selector
 (0%num) (0%num) (0%num) 0 [::] 0 [::].
Definition row_at index := nth default_row DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.selectors index.
Lemma row_member index : index < size DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.selectors ->
 List.In(row_at index) DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.selectors.
Proof. intro Bound. exact(nth_list_member DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.selector default_row _ index Bound). Qed.
Lemma row_disabled {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) index :
 index < size DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.selectors ->
 low 7(Store.acc(DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.source_id(row_at index))
 (ActualRegisterLane.ActualRegisterLane.lane_store view))<>from_nat 7 47 ->
 is_zero(Store.acc(DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.guard_id(row_at index))
 (ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof. intros Bound Different. exact(DUTLSUAtomicSelectorDisabled.DUTLSUAtomicSelectorDisabled.non_atomic_opcode_disables_row view _ (row_member index Bound) Different). Qed.
Lemma opcode_disables_0 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 low 7(Store.acc (48390%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))<>from_nat 7 47 ->
 DUTFunctionFUDomainLane0.DUTFunctionFUDomainLane0.atomic_disabled (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 intros Different guard Member. cbn [DUTFunctionFUDomainLane0.DUTFunctionFUDomainLane0.atomic_guards List.In] in Member.
 repeat destruct Member as [Eq|Member]; try contradiction; subst guard.
 - exact(row_disabled view 0 Logic.eq_refl Different).
 - exact(row_disabled view 1 Logic.eq_refl Different).
 - exact(row_disabled view 2 Logic.eq_refl Different).
 - exact(row_disabled view 3 Logic.eq_refl Different).
 - exact(row_disabled view 4 Logic.eq_refl Different).
 - exact(row_disabled view 5 Logic.eq_refl Different).
 - exact(row_disabled view 6 Logic.eq_refl Different).
 - exact(row_disabled view 7 Logic.eq_refl Different).
 - exact(row_disabled view 8 Logic.eq_refl Different).
 - exact(row_disabled view 9 Logic.eq_refl Different).
 - exact(row_disabled view 10 Logic.eq_refl Different).
 - exact(row_disabled view 11 Logic.eq_refl Different).
 - exact(row_disabled view 12 Logic.eq_refl Different).
Qed.
Lemma opcode_disables_1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 low 7(Store.acc (48345%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))<>from_nat 7 47 ->
 DUTFunctionFUDomainLane1.DUTFunctionFUDomainLane1.atomic_disabled (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 intros Different guard Member. cbn [DUTFunctionFUDomainLane1.DUTFunctionFUDomainLane1.atomic_guards List.In] in Member.
 repeat destruct Member as [Eq|Member]; try contradiction; subst guard.
 - exact(row_disabled view 13 Logic.eq_refl Different).
 - exact(row_disabled view 14 Logic.eq_refl Different).
 - exact(row_disabled view 15 Logic.eq_refl Different).
 - exact(row_disabled view 16 Logic.eq_refl Different).
 - exact(row_disabled view 17 Logic.eq_refl Different).
 - exact(row_disabled view 18 Logic.eq_refl Different).
 - exact(row_disabled view 19 Logic.eq_refl Different).
 - exact(row_disabled view 20 Logic.eq_refl Different).
 - exact(row_disabled view 21 Logic.eq_refl Different).
 - exact(row_disabled view 22 Logic.eq_refl Different).
 - exact(row_disabled view 23 Logic.eq_refl Different).
 - exact(row_disabled view 24 Logic.eq_refl Different).
 - exact(row_disabled view 25 Logic.eq_refl Different).
Qed.
Ltac function_member index := apply DUTFunctionPriorityBindings.DUTFunctionPriorityBindings.member_pending;
 change(List.In(nth (@Sskip VarOrder.T) DUTFunctionPriorityBindings.DUTFunctionPriorityBindings.statements index)
 DUTFunctionPriorityBindings.DUTFunctionPriorityBindings.statements);
 exact(nth_list_member LoCircuit.LoCircuit.stmt (@Sskip VarOrder.T) DUTFunctionPriorityBindings.DUTFunctionPriorityBindings.statements index Logic.eq_refl).
Ltac fu_member index := apply DUTFUPriorityBindings.DUTFUPriorityBindings.member_pending;
 change(List.In(nth (@Sskip VarOrder.T) DUTFUPriorityBindings.DUTFUPriorityBindings.statements index)
 DUTFUPriorityBindings.DUTFUPriorityBindings.statements);
 exact(nth_list_member LoCircuit.LoCircuit.stmt (@Sskip VarOrder.T) DUTFUPriorityBindings.DUTFUPriorityBindings.statements index Logic.eq_refl).
Lemma function_port_source {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 Store.acc(if second then (48406%num) else (48462%num))(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc(if second then (48522%num) else (49908%num))
 (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second; apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
 - function_member 261.
 - apply DUTFunctionPriorityBindings.DUTFunctionPriorityBindings.wire_type.
   cbn [DUTFunctionPriorityBindings.DUTFunctionPriorityBindings.wires List.In];tauto.
 - function_member 260.
 - apply DUTFunctionPriorityBindings.DUTFunctionPriorityBindings.wire_type.
   cbn [DUTFunctionPriorityBindings.DUTFunctionPriorityBindings.wires List.In];tauto.
Qed.
Lemma fu_port_source {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 Store.acc(if second then (48407%num) else (48463%num))(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc(if second then (48523%num) else (49909%num))
 (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct second; apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
 - fu_member 251.
 - apply DUTFUPriorityBindings.DUTFUPriorityBindings.wire_type.
   cbn [DUTFUPriorityBindings.DUTFUPriorityBindings.wires List.In];tauto.
 - fu_member 250.
 - apply DUTFUPriorityBindings.DUTFUPriorityBindings.wire_type.
   cbn [DUTFUPriorityBindings.DUTFUPriorityBindings.wires List.In];tauto.
Qed.
Theorem input_lsu_non_atomic {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 low 7(Store.acc(if second then (48345%num) else (48390%num))
 (ActualRegisterLane.ActualRegisterLane.lane_store view))<>from_nat 7 47 ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc(if second then (2917%num) else (3347%num))
 (ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1 ->
 nth false (LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc(if second then (2915%num) else (3346%num))
 (ActualRegisterLane.ActualRegisterLane.lane_store view))) 5=false.
Proof.
 intros Different FU.
 rewrite (DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view second)
 (fu_port_source view second) !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in FU.
 rewrite (DUTQueueFunctionDecoderRoute.DUTQueueFunctionDecoderRoute.queue_input_function view second)
 (function_port_source view second) !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 destruct second.
 - have [_ [_ UV]]:=DUTFUPriorityLane1.DUTFUPriorityLane1.field_48523 view.
   have [_ [_ FV]]:=DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.field_48522 view.
   rewrite UV in FU. rewrite FV.
   exact(DUTFunctionFUDomainLane1.DUTFunctionFUDomainLane1.lsu_function_bit5 _ (opcode_disables_1 view Different) FU).
 - have [_ [_ UV]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
   have [_ [_ FV]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49908 view.
   rewrite UV in FU. rewrite FV.
   exact(DUTFunctionFUDomainLane0.DUTFunctionFUDomainLane0.lsu_function_bit5 _ (opcode_disables_0 view Different) FU).
Qed.
Print Assumptions input_lsu_non_atomic.
End DUTDecoderLSUNonAtomic.
