From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowOwner DUTLSUInputNoFlush DUTLiveTrap DUTPageFaultException DUTLSUPFRoute EXForwardFlushEquality DUTLSUCompletionTokenHold DUTLSUCompletionRoute DUTLSUOuterCompletionRun DUTLSUPartialFlagTypes DUTMemoryArbiterHandshake DUTLSExecPartialResponse DUTLSExecPartialCompletion.
Module EXMemoryNormalPendingOwnerMinimalFacts.
Definition owned(state:LoCircuit.LoCircuit.module_state)tokens entry:Prop:=
 is_zero(Store.acc 45243%num(LoCircuit.LoCircuit.current_values state))=false ->
 exists e id,entry=Some e /\ EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=None.
Lemma two_bits (word:bits):size word= 2 ->exists a b,word=[::a;b].
Proof. destruct word as[|a[|b[|c rest]]];cbn;try discriminate. move=> _. exists a,b;reflexivity. Qed.
Theorem actual_validity q choices initial whole k states tokens stores entry labels cache query output phase previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens.
Proof.
 move=> History. have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 exact(EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens(EXMemoryReportJointWitness.EXMemoryReportJointWitness.source_tokens _ _ _ _ _ Origin)(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)).
Qed.
Theorem slot_live {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)tokens id:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>[EX Other] Slot.
 have Alias:Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7680%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply(EXValidFields.EXValidFields.control_reference view);cbn[EXValidBindings.EXValidBindings.control_equation_statements EXValidBindings.EXValidBindings.control_frontier List.In];tauto. }
 have Width:size(Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1.
 { rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have[b Word]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ Width.
 rewrite Slot in EX. unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied,EXWBCheckerTokenStep.EXWBCheckerTokenStep.active in EX.
 rewrite Word in EX. destruct b;first exact Word. discriminate EX.
Qed.
Theorem page_fault_clear {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Live Flush NoTrap.
 have Width:size(Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1.
 { rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_41561 view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have[b Word]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ Width.
 destruct b;last exact Word.
 have Fault:Store.acc 44973%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { rewrite(DUTLSUPFRoute.DUTLSUPFRoute.page_fault_alias view)Word. reflexivity. }
 have Trap:=DUTLiveTrap.DUTLiveTrap.exception_trap view Live Flush(DUTPageFaultException.DUTPageFaultException.pagefault_exception view Fault).
 rewrite Trap in NoTrap. discriminate NoTrap.
Qed.
Theorem partial_bit {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):exists b,Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::b].
Proof.
 have T1:TE.vtyp 45518%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.node_type_1;cbn[DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.targets_1 List.In];tauto. }
 have T2:TE.vtyp 45517%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.node_type_1;cbn[DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.targets_1 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45304%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 45518%num)(@Eref VarOrder.T 45517%num))ltac:(apply DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.member_pending;cbn[DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.statements List.In];tauto).
 have[_ Word]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45304%num 45518%num 45517%num T1 T2 Node.
 eexists. exact Word.
Qed.
Theorem full_response_next_idle {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 0.
Proof.
 move=> Word Partial Response.
 have Ready:=DUTLSUResponseRoute.DUTLSUResponseRoute.inner_ready view.
 have InnerResponse:is_zero(Store.acc 44946%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { rewrite(DUTLSUResponseRoute.DUTLSUResponseRoute.inner_valid_is_backend_valid view). exact Response. }
 have Present:=DUTLSExecPartialResponse.DUTLSExecPartialResponse.response_one view InnerResponse.
 have TR:TE.vtyp 44975%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSExecPartialResponseBindings.DUTLSExecPartialResponseBindings.wire_type;cbn[DUTLSExecPartialResponseBindings.DUTLSExecPartialResponseBindings.wires List.In];tauto. }
 have TV:TE.vtyp 44946%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSExecPartialResponseBindings.DUTLSExecPartialResponseBindings.wire_type;cbn[DUTLSExecPartialResponseBindings.DUTLSExecPartialResponseBindings.wires List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45506%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 44975%num)(@Eref VarOrder.T 44946%num))(DUTLSExecPartialResponseBindings.DUTLSExecPartialResponseBindings.statement_by_index 0(erefl true)).
 have[_ Fire]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45506%num 44975%num 44946%num TR TV Node.
 rewrite Ready Present in Fire. cbn[lsb splitlsb split_head]in Fire.
 have Width:size(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite Word size_from_nat.
 have Next:=DUTLSUInnerStateTransition.DUTLSUInnerStateTransition.next_state view Width.
 rewrite(DUTLSUInnerStateCases.DUTLSUInnerStateCases.mode_2 view Word)Fire Partial in Next.
 destruct(is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Next.
Qed.
Theorem next_busy_resets q choices inputs initial k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states):
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output ->
 is_zero(Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> History Flow Busy.
 have Width:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.inner_width _ _ _ _ _ _ Flow).
 have Next:=DUTLSUInnerStateTransition.DUTLSUInnerStateTransition.next_state view Width.
 have Reset:is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { case R:(is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next;first exact R.
   rewrite Next in Busy. discriminate Busy. }
 rewrite(DUTLSUResetEquality.DUTLSUResetEquality.same_reset view)in Reset.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Alias:=ActualResetInputWidth.ActualResetInputWidth.reached_reset_alias view initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k Reached.
 split;last exact Reset. rewrite -Alias. exact Reset.
Qed.
Print Assumptions next_busy_resets.
End EXMemoryNormalPendingOwnerMinimalFacts.
