From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingActiveQueryControls EXMemoryPendingFlowInvariant EXMemoryPendingQueryCorrespondence EXMemoryPendingOutputCorrespondence EXMemoryPendingOutputTransfer EXMemoryPendingWaitControlStep DUTMemoryPendingQueryFaultClear DUTMemoryQueryAlreadyOutObserve DUTMemoryQuietBusyState DUTLSUInnerStateWidth ActualResetInputWidth DUTLSUResetEquality.
Module EXMemoryPendingActiveQueryFlowStep.
Theorem active_query_preserves_flow q choices inputs initial sample samples future k states tokens stores entry labels cache query output
 p0 p1 phase after_phase older i0 s0 i1 previous edge_inputs after_inputs after_states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (prev:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 previous)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices after_phase states after_inputs after_states)c:
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some states ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output ->query=Some c ->
 (* Logical history cut: the final execution induction must supply this from the same surviving query. *)
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store prev)=from_nat 3 1 ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry)
 (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache)
 (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query)
 (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)query output).
Proof.
 move=> Whole Initialize Along Run History OldFlow QueryAt PreviousFU.
 have[OutputNone[NoOldCPU[Busy[NoCPU[NoNewCPU Backend]]]]]:=EXMemoryPendingActiveQueryControls.EXMemoryPendingActiveQueryControls.active_query_controls q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output phase previous edge_inputs view c History OldFlow QueryAt.
 destruct OldFlow as[InnerWidth FinishWidth OldMatches OldOutputMatches Separate QueryStage OutputStage CacheStage IdleStage PartialStage QueryWaitStage Owned].
 have Modes:=QueryStage c QueryAt.
 have FirstFlag:Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1 ->Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { move=> Word. have[_[_ Flag]]:=QueryWaitStage Word. exact Flag. }
 have[NextCases[ZeroFlag[OneFlag TransferPhase]]]:=EXMemoryPendingActiveQueryControls.EXMemoryPendingActiveQueryControls.active_next_phases choices p0 p1 phase older i0 s0 i1 previous edge_inputs states before prev view PreviousFU Modes FirstFlag Backend.
 pose new_tokens:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens.
 pose new_entry:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry.
 pose new_cache:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache.
 pose new_query:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query.
 pose new_output:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)query output.
 change(EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)new_tokens new_entry new_cache new_query new_output).
 have NewMatches:EXMemoryPendingQueryCorrespondence.EXMemoryPendingQueryCorrespondence.corresponds new_entry new_query.
 { exact(EXMemoryPendingQueryCorrespondence.EXMemoryPendingQueryCorrespondence.busy_preserves_correspondence q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output phase previous edge_inputs view History Busy OldMatches). }
 have NewOutputMatches:EXMemoryPendingQueryCorrespondence.EXMemoryPendingQueryCorrespondence.corresponds new_entry new_output.
 { exact(EXMemoryPendingOutputCorrespondence.EXMemoryPendingOutputCorrespondence.busy_preserves_output_correspondence q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output phase previous edge_inputs view History Busy OldMatches OldOutputMatches). }
 have InnerCarry:=DUTLSUInnerStateFrame.DUTLSUInnerStateFrame.current_carry choices phase after_phase previous edge_inputs states after_inputs after_states view after DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.InnerState.
 change(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))in InnerCarry.
 have FlagCarry:=DUTMemoryQueryAlreadyOutCarry.DUTMemoryQueryAlreadyOutCarry.current_carry choices phase after_phase previous edge_inputs states after_inputs after_states view after DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut.
 change(Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 3542%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))in FlagCarry.
 have InnerAfterWidth:=DUTLSUInnerStateWidth.DUTLSUInnerStateWidth.current_width_two choices phase after_phase previous edge_inputs states after_inputs after_states view after.
 have FlagAfterWidth:=DUTMemoryQueryAlreadyOutCarry.DUTMemoryQueryAlreadyOutCarry.current_width choices phase after_phase previous edge_inputs states after_inputs after_states view after DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have ResetAlias:=ActualResetInputWidth.ActualResetInputWidth.reached_reset_alias view initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k Reached.
 have ResetToInner:is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { by rewrite(DUTLSUResetEquality.DUTLSUResetEquality.same_reset view)ResetAlias. }
 have NewOutputCapture:forall d,new_output=Some d ->is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { move=> d At. unfold new_output,EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output in At.
   case Valid:(is_zero(Store.acc 3554%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))in At;first discriminate At.
   case Capture:(is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in At;last exact Capture.
   rewrite OutputNone in At. discriminate At. }
 have NewOutputInfo:forall d,new_output=Some d ->new_query=None /\ Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 2 /\Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
 { move=> d At. have Capture:=NewOutputCapture d At.
   have[Done Empty]:=EXMemoryPendingOutputTransfer.EXMemoryPendingOutputTransfer.busy_transfer_empties_query q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output phase previous edge_inputs view History Busy Capture.
   have[Next Flag]:=TransferPhase Capture.
   have RawReset:=EXMemoryPendingOutputCorrespondence.EXMemoryPendingOutputCorrespondence.next_output_reset_clear q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output phase previous edge_inputs view d History At.
   have Reset:=ResetToInner RawReset. rewrite Reset in Next.
   split;first exact Empty. split;[rewrite InnerCarry;exact Next|rewrite FlagCarry;exact Flag]. }
 have NewQueryInfo:forall d,new_query=Some d ->
  (Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 1 \/Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 2) /\
  exists id,EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_ex_token d=Some id /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token new_tokens=Some id /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token new_tokens=None.
 { move=> d At.
   have[Request[Capture[Metadata Hold]]]:=EXMemoryPendingBusyPipelineStep.EXMemoryPendingBusyPipelineStep.busy_preserves_pending_query view k tokens entry query Busy.
   have Same:d=c.
   { have Recorded:=At. unfold new_query in Recorded. rewrite Hold QueryAt in Recorded.
     case(is_zero(Store.acc 3566%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))in Recorded;first discriminate Recorded.
     injection Recorded as Same. symmetry;exact Same. }
   subst d.
   have PFWidth:size(Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1.
   { rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_41561 view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
   have[pf PFWord]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ PFWidth.
   have PF:Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
   { destruct pf;last exact PFWord.
     have[_ Empty]:=DUTMemoryPendingQueryFaultClear.DUTMemoryPendingQueryFaultClear.fault_drains_query q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output phase previous edge_inputs view History Busy PFWord.
     change(new_query=None)in Empty. rewrite Empty in At. discriminate At. }
   have RawReset:=EXMemoryPendingQueryCorrespondence.EXMemoryPendingQueryCorrespondence.next_query_reset_clear q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output phase previous edge_inputs view c History At.
   have Reset:=ResetToInner RawReset.
   split.
   - rewrite InnerCarry. destruct Modes as[One|Two].
     + exact(EXMemoryPendingActiveQueryControls.EXMemoryPendingActiveQueryControls.mode1_clear_next view One PF Reset).
     + have Next:=DUTMemoryQuietBusyState.DUTMemoryQuietBusyState.mode2_no_backend_next view Two Backend. rewrite Reset in Next. right;exact Next.
   - have[id[Captured[EX WB]]]:=Owned c QueryAt.
     have[e[Entry[SameToken Rest]]]:=OldMatches c QueryAt.
     have CaptureToken:EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id by rewrite SameToken Captured.
     have Wait:EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token new_tokens=Some id /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token new_tokens=None.
     { destruct Modes as[One|Two].
       - have[_[_[NextEX NextWB]]]:=EXMemoryPendingWaitControlStep.EXMemoryPendingWaitControlStep.owned_wait_no_response q choices inputs initial sample samples future k states tokens stores entry labels cache query output phase previous edge_inputs view e id 1 Whole Initialize Along Run History Entry CaptureToken EX WB(or_introl erefl)One PF Backend.
         rewrite RawReset in NextEX. exact(conj NextEX NextWB).
       - have[_[_[NextEX NextWB]]]:=EXMemoryPendingWaitControlStep.EXMemoryPendingWaitControlStep.owned_wait_no_response q choices inputs initial sample samples future k states tokens stores entry labels cache query output phase previous edge_inputs view e id 2 Whole Initialize Along Run History Entry CaptureToken EX WB(or_intror(or_introl erefl))Two PF Backend.
         rewrite RawReset in NextEX. exact(conj NextEX NextWB). }
     exists id. exact(conj Captured Wait). }
 constructor.
 - exact InnerAfterWidth.
 - exact FlagAfterWidth.
 - exact NewMatches.
 - exact NewOutputMatches.
 - case At:new_output=>[d|].
   + left;exact(proj1(NewOutputInfo d At)).
   + right;reflexivity.
 - move=> d At. exact(proj1(NewQueryInfo d At)).
 - move=> d At. exact(proj2(NewOutputInfo d At)).
 - move=> Credit. exact(False_rect _(NoNewCPU Credit)).
 - move=> Mode. have EmptyQ:new_query=None.
   { case At:new_query=>[d|];last reflexivity. have Cases:=proj1(NewQueryInfo d At). destruct Cases as[Word|Word];rewrite Word in Mode;discriminate Mode. }
   have EmptyO:new_output=None.
   { case At:new_output=>[d|];last reflexivity. have[_[Word _]]:=NewOutputInfo d At. rewrite Word in Mode. discriminate Mode. }
   have Flag:Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
   { rewrite FlagCarry. apply ZeroFlag. rewrite -InnerCarry. exact Mode. }
   exact(conj EmptyQ(conj EmptyO(conj NoNewCPU Flag))).
 - move=> Mode. rewrite InnerCarry in Mode. destruct NextCases as[Word|[Word|Word]];rewrite Word in Mode;discriminate Mode.
 - move=> Mode. have EmptyO:new_output=None.
   { case At:new_output=>[d|];last reflexivity. have[_[Word _]]:=NewOutputInfo d At. rewrite Word in Mode. discriminate Mode. }
   have Flag:Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
   { rewrite FlagCarry. apply OneFlag. rewrite -InnerCarry. exact Mode. }
   exact(conj EmptyO(conj NoNewCPU Flag)).
 - move=> d At. exact(proj2(NewQueryInfo d At)).
Qed.
Print Assumptions active_query_preserves_flow.
End EXMemoryPendingActiveQueryFlowStep.
