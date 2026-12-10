From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportExecutionAncestorHeadTargetQueue EXMemoryReportExecutionAncestorHeadTransport EXMemoryReportExecutionAncestorResetFacts.
Module EXMemoryReportExecutionAncestorHead.
Lemma peel q choices initial whole n p last:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole n.+1 p last ->exists middle,EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole p middle /\ EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole n middle last.
Proof. move=> Chain. inversion Chain;subst. eexists;split;eassumption. Qed.
Lemma zero_same q choices initial whole p last:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole 0 p last ->p=last.
Proof. move=> Chain. inversion Chain;subst;reflexivity. Qed.
Lemma two_links q choices initial whole p last:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole 2 p last ->exists middle,EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole p middle /\ EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole middle last.
Proof.
 move=> Chain. have[middle[First Rest]]:=peel _ _ _ _ 1 _ _ Chain.
 have[finish[Second Zero]]:=peel _ _ _ _ 0 _ _ Rest.
 have Same:=zero_same _ _ _ _ _ _ Zero. subst finish. exists middle. exact(conj First Second).
Qed.
Lemma three_links q choices initial whole p last:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole 3 p last ->exists middle old,EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole p middle /\ EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole middle old /\ EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole old last.
Proof.
 move=> Chain. have[middle[First Rest]]:=peel _ _ _ _ 2 _ _ Chain.
 have[old[Second Third]]:=two_links _ _ _ _ _ _ Rest.
 exists middle,old. exact(conj First(conj Second Third)).
Qed.
Section Hold.
Context(q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)(choices:LoFormalExpr.LoFormalExpr.invalid_choices)(inputs:seq(VarOrder.T*seq bits))(initial:LoCircuit.LoCircuit.circuit_state).
Hypothesis Initialize:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Support:MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial.
Theorem two_link_old_singleton p old last captured owner:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)p old ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)old last ->
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(EXMemoryReportExecutionAncestorHeadTransport.EXMemoryReportExecutionAncestorHeadTransport.point_store p))=false ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices p=[::Some captured] ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices last)=Some owner ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices old=[::Some captured].
Proof.
 move=> First Last Accepted Singleton Slot.
 have Normal:=EXMemoryReportExecutionAncestorResetFacts.EXMemoryReportExecutionAncestorResetFacts.checker_next_implies_previous_normal _ _ _ _ _ _ _ Last Slot.
 have Hold:=EXMemoryReportExecutionAncestorHeadTransport.EXMemoryReportExecutionAncestorHeadTransport.accepted_link_hold q choices inputs initial Initialize Along Support p old First Accepted.
 change(EXMemoryReportExecutionAncestorHeadTransport.EXMemoryReportExecutionAncestorHeadTransport.point_normal q old=true)in Normal.
 rewrite Normal Singleton in Hold. exact Hold.
Qed.
Theorem three_link_old_singleton p middle old last captured owner:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)p middle ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)middle old ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)old last ->
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(EXMemoryReportExecutionAncestorHeadTransport.EXMemoryReportExecutionAncestorHeadTransport.point_store p))=false ->
 Store.acc 45304%num(EXMemoryReportExecutionAncestorHeadTransport.EXMemoryReportExecutionAncestorHeadTransport.point_store p)=[::true] ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices p=[::Some captured] ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices last)=Some owner ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices old=[::Some captured].
Proof.
 move=> First Second Last Accepted Partial Singleton Slot.
 have NormalOld:=EXMemoryReportExecutionAncestorResetFacts.EXMemoryReportExecutionAncestorResetFacts.checker_next_implies_previous_normal _ _ _ _ _ _ _ Last Slot.
 have WBOld:=EXMemoryReportExecutionAncestorResetFacts.EXMemoryReportExecutionAncestorResetFacts.checker_next_has_previous_wb _ _ _ _ _ _ _ Last Slot.
 have NormalMiddle:=EXMemoryReportExecutionAncestorResetFacts.EXMemoryReportExecutionAncestorResetFacts.wb_next_implies_previous_normal _ _ _ _ _ _ _ Second WBOld.
 change(EXMemoryReportExecutionAncestorHeadTransport.EXMemoryReportExecutionAncestorHeadTransport.point_normal q old=true)in NormalOld.
 change(EXMemoryReportExecutionAncestorHeadTransport.EXMemoryReportExecutionAncestorHeadTransport.point_normal q middle=true)in NormalMiddle.
 have Hold1:=EXMemoryReportExecutionAncestorHeadTransport.EXMemoryReportExecutionAncestorHeadTransport.accepted_link_hold q choices inputs initial Initialize Along Support p middle First Accepted.
 rewrite NormalMiddle Singleton in Hold1.
 have Idle:=EXMemoryReportExecutionAncestorHeadTransport.EXMemoryReportExecutionAncestorHeadTransport.accepted_link_cache_idle q choices inputs initial Initialize Along Support p middle First Accepted.
 have Quiet:=EXMemoryReportExecutionAncestorHeadTransport.EXMemoryReportExecutionAncestorHeadTransport.idle_link_quiet _ _ _ _ _ _ Second Idle.
 have WB:=EXMemoryReportExecutionAncestorHeadTransport.EXMemoryReportExecutionAncestorHeadTransport.partial_link_wb_empty q choices inputs initial Initialize Along Support p middle First Accepted Partial.
 have Unobserved:=EXMemoryReportExecutionAncestorHeadTransport.EXMemoryReportExecutionAncestorHeadTransport.wb_empty_link_reference_false _ _ _ _ _ _ Second WB.
 have Hold2:=EXMemoryReportExecutionAncestorHeadTransport.EXMemoryReportExecutionAncestorHeadTransport.quiet_link_hold _ _ _ _ _ _ Second Unobserved Quiet.
 rewrite NormalOld Hold1 in Hold2. exact Hold2.
Qed.
End Hold.
Section Enabled.
Context {choices states previous edge_inputs}(k:nat)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states).
Theorem write_enabled_old_head inputs initial tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.uninterrupted_memory_captures choices inputs initial ->
 MemoryCompletionSupportLayer.MemoryCompletionSupportLayer.completion_no_trap_run choices inputs initial ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial ->
 MemorySuccessfulReferenceSafetyV2.MemorySuccessfulReferenceSafetyV2.successful_reference_run choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 78)lo_module_0_ports lo_module_0_stmts lo_assert_78_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 exists owner issue captured old,
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) old (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output) /\
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices old=[::Some captured] /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner /\ stores owner=Some issue.
Proof.
 move=> Initialize Along Decode CompleteSupport PendingSupport Safety Execution Enabled.
 destruct(EXMemoryReportExecutionAncestorHeadTargetQueue.EXMemoryReportExecutionAncestorHeadTargetQueue.write_enabled_target_queue k view MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue inputs initial tokens stores entry labels cache query output Initialize Along Decode CompleteSupport PendingSupport Execution Enabled)
 as[owner[issue[r[old1[samples1[past1[tokens1[stores1[entry1[labels1[cache1[query1[output1[pv1[captured[Slot[PE1[Time[At[At1[Entry1[Token[Kind[Mode[Backend[Gate[ReportReset[Normal Chain]]]]]]]]]]]]]]]]]]]]]]]]]]]].
 have[Singleton Accepted]:=EXMemoryReportExecutionAncestorHeadTransport.EXMemoryReportExecutionAncestorHeadTransport.report_singleton MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices inputs initial Initialize Along PendingSupport Safety (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of pv1 tokens1 stores1 entry1 labels1 cache1 query1 output1) captured PE1 Entry1 Mode Normal(proj1 Gate).
 destruct Chain as[[Offset Anc]|[Offset[Anc Partial]]].
 - have[old[First Last]]:=two_links _ _ _ _ _ _ Anc.
   have Head:=two_link_old_singleton MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices inputs initial Initialize Along PendingSupport _ old _ captured owner First Last Accepted Singleton Slot.
   exists owner,issue,captured,old. exact(conj Last(conj Head(conj Token(conj Slot At)))).
 - have[middle[old[First[Second Last]]]]:=three_links _ _ _ _ _ _ Anc.
   have Head:=three_link_old_singleton MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices inputs initial Initialize Along PendingSupport _ middle old _ captured owner First Second Last Accepted Partial Singleton Slot.
   exists owner,issue,captured,old. exact(conj Last(conj Head(conj Token(conj Slot At)))).
Qed.
Theorem read_enabled_old_head inputs initial tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.uninterrupted_memory_captures choices inputs initial ->
 MemoryCompletionSupportLayer.MemoryCompletionSupportLayer.completion_no_trap_run choices inputs initial ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial ->
 MemorySuccessfulReferenceSafetyV2.MemorySuccessfulReferenceSafetyV2.successful_reference_run choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 81)lo_module_0_ports lo_module_0_stmts lo_assert_81_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 exists owner issue captured old,
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) old (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output) /\
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices old=[::Some captured] /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner /\ stores owner=Some issue.
Proof.
 move=> Initialize Along Decode CompleteSupport PendingSupport Safety Execution Enabled.
 destruct(EXMemoryReportExecutionAncestorHeadTargetQueue.EXMemoryReportExecutionAncestorHeadTargetQueue.read_enabled_target_queue k view MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue inputs initial tokens stores entry labels cache query output Initialize Along Decode CompleteSupport PendingSupport Execution Enabled)
 as[owner[issue[r[old1[samples1[past1[tokens1[stores1[entry1[labels1[cache1[query1[output1[pv1[captured[Slot[PE1[Time[At[At1[Entry1[Token[Kind[Mode[Backend[Gate[ReportReset[Normal Chain]]]]]]]]]]]]]]]]]]]]]]]]]]]].
 have[Singleton Accepted]:=EXMemoryReportExecutionAncestorHeadTransport.EXMemoryReportExecutionAncestorHeadTransport.report_singleton MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial Initialize Along PendingSupport Safety (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of pv1 tokens1 stores1 entry1 labels1 cache1 query1 output1) captured PE1 Entry1 Mode Normal(proj1 Gate).
 destruct Chain as[[Offset Anc]|[Offset[Anc Partial]]].
 - have[old[First Last]]:=two_links _ _ _ _ _ _ Anc.
   have Head:=two_link_old_singleton MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial Initialize Along PendingSupport _ old _ captured owner First Last Accepted Singleton Slot.
   exists owner,issue,captured,old. exact(conj Last(conj Head(conj Token(conj Slot At)))).
 - have[middle[old[First[Second Last]]]]:=three_links _ _ _ _ _ _ Anc.
   have Head:=three_link_old_singleton MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial Initialize Along PendingSupport _ middle old _ captured owner First Second Last Accepted Partial Singleton Slot.
   exists owner,issue,captured,old. exact(conj Last(conj Head(conj Token(conj Slot At)))).
Qed.
End Enabled.
Print Assumptions write_enabled_old_head.
Print Assumptions read_enabled_old_head.
End EXMemoryReportExecutionAncestorHead.
