From Coq Require Import List ZArith PArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTLSUSATPRoute DUTMemoryRequestPipelineFaultHitHold DUTMemoryRequestPipelineHitFaultBlocksOutput DUTMemoryRequestPipelineFaultChoice.
Module DUTMemoryRequestPipelineSuccessfulNoFault.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma return_guard_state {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 size(Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 ->
 Store.acc 4953%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 4.
Proof.
 move=> Width Guard. have[a[b[c Mode]]]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.three_bits _ Width.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4953%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4298%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]))(DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.statement_by_index 61(erefl true)).
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4953%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4298%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; true])) Node(erefl true).
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4298 view)Mode in Value.
 destruct a,b,c;cbn in Value;rewrite Value in Guard;try discriminate Guard;exact Mode.
Qed.
Theorem successful_capture_no_fault choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->
 is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 Store.acc 3643%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false] /\Store.acc 3642%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
Proof.
 move=> FU Capture.
 have Query:=DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.output_capture_needs_query after Capture.
 have Satp:=DUTLSUSATPRoute.DUTLSUSATPRoute.live_query_lsu_satp_holds choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 before view after FU Query.
 have AliasLoad:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection after 3643%num 4302%num 1(DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.statement_by_index 67(erefl true))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3643 after).
 have AliasStore:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection after 3642%num 4300%num 1(DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.statement_by_index 68(erefl true))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3642 after).
 have LoadWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p1 p2 s0 i1 s1 i2 s2 view after DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault.
 have StoreWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p1 p2 s0 i1 s1 i2 s2 view after DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ LoadWidth)in AliasLoad.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ StoreWidth)in AliasStore.
 have Exclude:(Store.acc 3643%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true] \/Store.acc 3642%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true])->False.
 { move=> Fault.
   have RawFault:Store.acc 4302%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true] \/Store.acc 4300%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true].
   { by rewrite -AliasLoad -AliasStore. }
   have Choice:=DUTMemoryRequestPipelineFaultChoice.DUTMemoryRequestPipelineFaultChoice.successful_capture_fault_choice after Capture.
   have Guard:Store.acc 4953%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true].
   { destruct Choice as[[ZeroLoad ZeroStore]|Guard];last exact Guard.
     destruct Fault as[Load|Store];[rewrite ZeroLoad in Load;discriminate Load|rewrite ZeroStore in Store;discriminate Store]. }
   have Width:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p1 p2 s0 i1 s1 i2 s2 view after DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState.
   have Mode:=return_guard_state after Width Guard.
   have OldHit:is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
   { case Hit:(is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
     have[ZeroLoad ZeroStore]:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.current_return_no_hit choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 before view after Hit Mode.
     destruct RawFault as[Load|Store];[rewrite ZeroLoad in Load;discriminate Load|rewrite ZeroStore in Store;discriminate Store]. }
   have HitEqual:=DUTMemoryRequestPipelineFaultHitHold.DUTMemoryRequestPipelineFaultHitHold.fault_live_same_satp_hit_holds choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 before view after RawFault Query Satp.
   have CurrentHit:is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false by rewrite HitEqual.
   have NodeHit:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes after 4936%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3622%num)) (@Eref VarOrder.T (5440%num)))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 3(erefl true)).
   have HitWord:=DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one after 4936%positive (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3622%num)) (@Eref VarOrder.T (5440%num)))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4936 after)(erefl true)NodeHit.
   unfold DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values in HitWord. rewrite CurrentHit in HitWord.
   have Disabled:=DUTMemoryRequestPipelineHitFaultBlocksOutput.DUTMemoryRequestPipelineHitFaultBlocksOutput.hit_fault_disables_output after HitWord Fault.
   rewrite Disabled in Capture. discriminate Capture. }
 have WordLoad:=DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.connection_one after 3643%positive(@Eref VarOrder.T 4302%num)(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3643 after)(DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.statement_by_index 67(erefl true)).
 have WordStore:=DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.connection_one after 3642%positive(@Eref VarOrder.T 4300%num)(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3642 after)(DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.statement_by_index 68(erefl true)).
 split.
 - case Bit:(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values after 3643%positive)in WordLoad;last exact WordLoad.
   exact(False_rect _(Exclude(or_introl WordLoad))).
 - case Bit:(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values after 3642%positive)in WordStore;last exact WordStore.
   exact(False_rect _(Exclude(or_intror WordStore))).
Qed.
Print Assumptions successful_capture_no_fault.
End DUTMemoryRequestPipelineSuccessfulNoFault.
