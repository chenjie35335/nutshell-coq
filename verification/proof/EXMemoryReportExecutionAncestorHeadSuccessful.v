From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTLSUPartialFlagBinary EXMemoryReportExecutionAncestorPartial EXMemoryNormalPendingOwner EXMemoryPendingReportFlags EXMemoryPartialCompletionPredecessor EXMemoryPendingBusyPipelineStep ActualResetInputWidth DUTLSUResetEquality.
Module EXMemoryReportExecutionAncestorHeadSuccessful.
Lemma same_joint q choices initial whole k older inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states)tokens stores entry labels cache query output:
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k older inputs states view tokens stores entry labels cache query output ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.history choices k states tokens stores entry.
Proof.
 move=> E. have H:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have P:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ H.
 have C:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ P.
 have Q:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue _ _ _ _ _ _ _ _ _ C.
 exact(EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint _ _ _ _ _ _ _ _ Q).
Qed.
Lemma same_execution_reset_alias q choices initial whole k older inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states)tokens stores entry labels cache query output:
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k older inputs states view tokens stores entry labels cache query output ->
 Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 intros E.
 have H:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ H(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 exact(ActualResetInputWidth.ActualResetInputWidth.reached_reset_alias view initial whole k Reached).
Qed.
Theorem phase_report_same_owner q choices inputs initial k older edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)tokens stores entry labels cache query output owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 ((Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 /\is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false) \/Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 3) ->
 exists r previous samples past ptokens pstores pentry plabels pcache pquery poutput,
 exists pv:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle r)previous samples past,
 exists e,
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)r previous samples past pv ptokens pstores pentry plabels pcache pquery poutput /\
 (k=r \/k=r.+1) /\pentry=Some e /\EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some owner /\
 stores owner=pstores owner /\
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store pv)=from_nat 2 2 /\
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store pv))=false /\
 DUTMemoryReportFlagLiveStep.DUTMemoryReportFlagLiveStep.live(ActualRegisterLane.ActualRegisterLane.lane_store pv) /\
 is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store pv))=true /\
 ((k=r /\ EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) 0 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of pv ptokens pstores pentry plabels pcache pquery poutput) (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)) \/
 (k=r.+1 /\ EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) 1 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of pv ptokens pstores pentry plabels pcache pquery poutput) (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output) /\ Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store pv)=[::true])).
Proof.
 move=> Initialize Along Support Execution CurrentEX CurrentReset Phase.
 have Busy:is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { destruct Phase as[[Mode Backend]|Mode];rewrite Mode;reflexivity. }
 have Owned:=EXMemoryNormalPendingOwner.EXMemoryNormalPendingOwner.pending_same_ex_owner q choices inputs initial k older edge_inputs states view tokens stores entry labels cache query output Initialize Along Support Execution.
 destruct(Owned Busy)as[e[id[Entry[Token[Slot WB]]]]].
 rewrite CurrentEX in Slot. injection Slot as Same. subst id.
 destruct Phase as[[Mode Backend]|Mode].
 - have Flags:=EXMemoryPendingReportFlags.EXMemoryPendingReportFlags.same_execution_pending_flags q choices inputs initial k older edge_inputs states view tokens stores entry labels cache query output Initialize Along Execution(or_intror Mode).
   have ReportReset:is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { rewrite -(same_execution_reset_alias _ _ _ _ _ _ _ _ view _ _ _ _ _ _ _ Execution). exact CurrentReset. }
   exists k,older,edge_inputs,states,tokens,stores,entry,labels,cache,query,output,view,e.
   split;first exact Execution. split;first exact(or_introl Logic.eq_refl).
   split;first exact Entry. split;first exact Token. split;first reflexivity.
   split;first exact Mode. split;first exact Backend. split;first exact Flags.
   split;first exact ReportReset. left. split;first reflexivity. apply EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.here.
 - destruct(EXMemoryReportExecutionAncestorPartial.EXMemoryReportExecutionAncestorPartial.partial_same_execution_predecessor q choices inputs initial k states tokens stores entry labels cache query output older edge_inputs view Initialize Along Execution Mode)as[r[previous[samples[past[ptokens[pstores[pentry[plabels[pcache[pquery[poutput[pv[PE Rest]]]]]]]]]]]]].
   destruct Rest as[Offset[Older[Tokens[Stores[Entries[Cache[Query[Output[Labels[Mode2[Backend[Partial[Reset Link]]]]]]]]]]]]].
   have PrevBusy:is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store pv))=false by rewrite Mode2.
   have[_[_[Hold QueryHold]]]:=EXMemoryPendingBusyPipelineStep.EXMemoryPendingBusyPipelineStep.busy_preserves_pending_query pv r ptokens pentry pquery PrevBusy.
   rewrite Hold Entry in Entries.
   have PrevEntry:pentry=Some e.
   { case R:(is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store pv)))in Entries;last discriminate Entries. exact(Logic.eq_sym Entries). }
   have Joint:=same_joint _ _ _ _ _ _ _ _ pv _ _ _ _ _ _ _ PE.
   have Witness:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.same_history_capture_witness _ _ _ _ _ _ Joint e PrevEntry.
   have Bound:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed_token_bound _ _ _ _ Witness Token.
   have Age:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.capture_earlier _ _ _ _ _ _ Joint e PrevEntry.
   have Maps:stores owner=pstores owner.
   { rewrite Stores. exact(EXMemoryReportJointWitness.EXMemoryReportJointWitness.record_issue_preserves_older r _ pstores owner(ltn_trans Bound Age)). }
   have Flags:=EXMemoryPendingReportFlags.EXMemoryPendingReportFlags.same_execution_pending_flags q choices inputs initial r previous samples past pv ptokens pstores pentry plabels pcache pquery poutput Initialize Along PE(or_intror Mode2).
   have ReportReset:is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store pv))=true.
   { rewrite -(same_execution_reset_alias _ _ _ _ _ _ _ _ pv _ _ _ _ _ _ _ PE) -(DUTLSUResetEquality.DUTLSUResetEquality.same_reset pv). exact Reset. }
   exists r,previous,samples,past,ptokens,pstores,pentry,plabels,pcache,pquery,poutput,pv,e.
   split;first exact PE. split;first exact(or_intror Offset).
   split;first exact PrevEntry. split;first exact Token. split;first exact Maps.
   split;first exact Mode2. split;first exact Backend. split;first exact Flags.
   split;first exact ReportReset. right. split;first exact Offset.
   have[bit Word]:=DUTLSUPartialFlagBinary.DUTLSUPartialFlagBinary.partial_bit pv.
   have PartialWord:Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store pv)=[::true].
   { destruct bit;first exact Word. rewrite Word in Partial. discriminate Partial. }
   split;last exact PartialWord.
   eapply EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.earlier;first exact Link. apply EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.here.
Qed.
Print Assumptions phase_report_same_owner.
End EXMemoryReportExecutionAncestorHeadSuccessful.
