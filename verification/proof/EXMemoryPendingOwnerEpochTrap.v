From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingOwnerCausalStep EXMemoryNormalCompletionOwnerCases.
Module EXMemoryPendingOwnerEpochTrap.










Definition busy choices(p:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=
 is_zero(Store.acc 45243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p)))=false.
Inductive busy_chain q choices initial whole:nat->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->Prop:=
| busy_here:forall p,busy choices p ->busy_chain q choices initial whole 0 p p
| busy_earlier:forall n p middle finish,NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole p middle ->
 busy choices p ->busy_chain q choices initial whole n middle finish ->busy_chain q choices initial whole n.+1 p finish.
Lemma busy_chain_extend q choices initial whole n p finish next:
 busy_chain q choices initial whole n p finish ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole finish next ->
 busy choices next ->busy_chain q choices initial whole n.+1 p next.
Proof.
 move=>Chain. induction Chain as[p Busy|n p middle finish Link Busy Chain IH];move=>Last NextBusy.
 - exact(busy_earlier q choices initial whole 0 p next next Last Busy(busy_here q choices initial whole next NextBusy)).
 - exact(busy_earlier q choices initial whole n.+1 p middle next Link Busy(IH Last NextBusy)).
Qed.
Lemma busy_chain_actual_ancestor q choices initial whole n p finish:
 busy_chain q choices initial whole n p finish ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole n p finish.
Proof.
 move=>Chain. induction Chain as[p Busy|n p middle finish Link Busy Chain IH].
 - apply NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.here.
 - exact(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.earlier q choices initial whole n p middle finish Link IH).
Qed.
Definition current_epoch_trap q choices initial whole(finish:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=
 exists n source next,NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole source next /\
 busy_chain q choices initial whole n next finish /\
 NutProof.EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.owned(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices source))(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices source)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices source) /\
 is_zero(Store.acc 42680%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices source)))=false /\
 MemoryProofSupportLayers.MemoryProofSupportLayers.memory_window(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices source)) /\
 is_zero(Store.acc 2%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices source)))=true.
Lemma epoch_trap_extend q choices initial whole p next:
 current_epoch_trap q choices initial whole p ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole p next ->busy choices next ->
 current_epoch_trap q choices initial whole next.
Proof.
 move=>[n[source[after[Link[Chain Cause]]]]]Last NextBusy.
 exists n.+1,source,after. split;first exact Link. split;last exact Cause.
 exact(busy_chain_extend q choices initial whole n after p next Chain Last NextBusy).
Qed.
Theorem pending_owned_or_current_epoch_trap q choices inputs initial k older edge_inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output ->
 NutProof.EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.owned(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry \/
 current_epoch_trap q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
 (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output).
Proof.
 move=>Initialize Along E. induction E as
 [initial_inputs edge_inputs states view First Prefix FirstHistory |
 k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 E IH Prefix NextHistory].
 - left. move=>Busy.
   have Inner:=DUTLSUInnerStateFrame.DUTLSUInnerStateFrame.first_edge_idle choices initial_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)edge_inputs states view First.
   rewrite Inner in Busy. discriminate Busy.
 - have Link:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link_next q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 E Prefix NextHistory.
   case IdleAfter:(is_zero(Store.acc 45243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1))).
   + left. move=>Busy. rewrite IdleAfter in Busy. discriminate Busy.
   + have Before:NutProof.EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.owned(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens entry \/
     current_epoch_trap q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of v0 tokens stores entry labels cache query output).
     { destruct IH as[Owned|Trap];first by left.
       case IdleBefore:(is_zero(Store.acc 45243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))).
       - left. move=>Busy. rewrite IdleBefore in Busy. discriminate Busy.
       - right;exact Trap. }
     destruct Before as[Owned|Trap].
     * have[Flow Window]:=NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_preserves_flow q choices inputs initial k older i0 s0 v0 tokens stores entry labels cache query output Initialize Along E.
     have[NextOwned|Cause]:=EXMemoryPendingOwnerCausalStep.EXMemoryPendingOwnerCausalStep.advance_owned_or_local_trap
     q choices inputs initial k older i0 s0 v0 tokens stores entry labels cache query output i1 s1 v1 Initialize Along E Flow Owned.
       -- left;exact NextOwned.
       -- right. exists 0,(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of v0 tokens stores entry labels cache query output),
       (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of v1(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)
       (EXFunctionHistory.EXFunctionHistory.record_issue k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)
       (NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)
       (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)labels)
       (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens cache)
       (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens query)
       (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)query output)).
       split;first exact Link. split;first (apply busy_here;exact IdleAfter). split;first exact Owned. exact Cause.
     * right. exact(epoch_trap_extend q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)_ _ Trap Link IdleAfter).
Qed.
Theorem epoch_trap_source_launch_or_live q choices initial whole finish:
 current_epoch_trap q choices initial whole finish ->
 exists n source next,NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole source next /\
 busy_chain q choices initial whole n next finish /\
 is_zero(Store.acc 42680%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices source)))=false /\
 MemoryProofSupportLayers.MemoryProofSupportLayers.memory_window(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices source)) /\
 is_zero(Store.acc 2%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices source)))=true /\
 (is_zero(Store.acc 45243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices source)))=true \/
 exists captured owner,NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices source=Some captured /\NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner /\
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices source)=Some owner /\NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices source)=None).
Proof.
 move=>[n[source[next[Link[Chain[Owned[Trap[Window Reset]]]]]]]].
 exists n,source,next. split;first exact Link. split;first exact Chain.
 split;first exact Trap. split;first exact Window. split;first exact Reset.
 case Idle:(is_zero(Store.acc 45243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices source))));first by left.
 right. exact(Owned Idle).
Qed.
End EXMemoryPendingOwnerEpochTrap.
Print Assumptions EXMemoryPendingOwnerEpochTrap.pending_owned_or_current_epoch_trap.
