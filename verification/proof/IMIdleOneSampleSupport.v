From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion ActualRegisterLane.
From NutProof Require IMIdleOneSampleExecution IMIdleOneSampleAssumptions FrontendIMInstructionDomain DUTIBFInvalidInput LoadIMAllLoadsJointRun CSRRFTrackedActiveOwner LoExecuteSamplesInversion EXMemoryRequestPipelineTrace.
Module IMIdleOneSampleSupport.














Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Local Opaque lo_module_0_stmts firrtl.LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem frontend_domain choices initial_sample initial:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_sample true=Some initial ->
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.inputs).
Proof.
 move=>Initialize id store[prefix[suffix[states[state[Whole[Length[Execute[Root Same]]]]]]]][Valid Reset].
 rewrite NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.prefix_samples in Whole.
 destruct prefix as[|sample prefix];first by cbn[size]in Length;discriminate Length.
 destruct prefix as[|extra prefix];last discriminate Whole.
 destruct suffix as[|extra suffix];last discriminate Whole.
 cbn[cat]in Whole. injection Whole as Word. subst sample.
 have[next[Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv choices 0[::lo_module_0]0%num(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)[::]initial states Execute.
 cbn[firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples]in Tail. injection Tail as Equal. subst next.
 have[view _]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle 0)initial(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)states Evaluate.
 have Invalid:=IMIdleOneSampleAssumptions.IMIdleOneSampleAssumptions.first_frontend_input_invalid choices initial_sample initial(firrtl.LoFormalExpr.LoFormalExpr.Cycle 0)(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)states view Initialize.
 have Off:=DUTIBFInvalidInput.DUTIBFInvalidInput.no_output view Invalid.
 have ViewRoot:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in ViewRoot. injection ViewRoot as State. subst state.
 subst store. change(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Valid. rewrite Off in Valid. discriminate Valid.
Qed.
Lemma legacy_idle k before after:
 is_zero(Store.acc 9772%num after)=true ->NutProof.RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.allowed k before after.
Proof.
 move=>Idle. repeat first[solve[exact Idle]|solve[right;left;exact Idle]|left].
Qed.
Theorem run_support choices initial:NutProof.LoadIMAllLoadsJointRun.LoadIMAllLoadsJointRun.run_support choices NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.inputs initial.
Proof.
 move=>current records next_inputs next_states after Execution Evaluate.
 destruct Execution as[reset_inputs edge_inputs states view Initialize First Prefix History|before later oldrecords Past Link Step].
 - cbn[NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual NutProof.LoadIMAllLoadsJointRun.LoadIMAllLoadsJointRun.store]in Evaluate|-*.
   have Ledger:=ledger_first choices reset_inputs initial 0 edge_inputs states view Initialize First.
   have Idle:is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=true.
   { case Active:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)));first reflexivity.
     have[owner Checker]:=CSRRFTrackedActiveOwner.CSRRFTrackedActiveOwner.active_checker_owner choices 0 initial edge_inputs states next_inputs next_states
      EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)[::]view after Ledger Evaluate Active.
     cbn[NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]in Checker.
     case:(is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Checker;discriminate Checker. }
   left. exact(legacy_idle 0(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)Idle).
 - exfalso.
   destruct Link as[k older i0 s0 i1 s1 tokens stores captured labels cache query output v0 v1 Actual Prefix History].
   have Reached:=NutProof.EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.inputs)k.+1 s1
    (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)(EXFunctionHistory.EXFunctionHistory.record_issue k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)
    (EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens captured)
    (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens captured)labels)
    (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens cache)
    (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens query)
    (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)query output)History(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v1).
   destruct Reached as[prefix[suffix[states[root[Whole[Length Rest]]]]]].
   have Bound:size prefix<=size(LoRunPrefixSamples.LoRunPrefixSamples.samples NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.inputs).
   { rewrite Whole seq.size_cat. exact (leq_addr (size suffix) (size prefix)). }
   rewrite NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.prefix_samples /= Length in Bound. move/leP:Bound=>Bound. lia.
Qed.
Theorem actual_run_assumptions_and_support:
 exists initial result,
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)true=Some initial /\
 generated_lo_run NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.choices NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.inputs=Some result /\lo_assumptions_along NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.choices NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.inputs /\
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.inputs) /\NutProof.LoadIMAllLoadsJointRun.LoadIMAllLoadsJointRun.run_support NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.choices NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.inputs initial.
Proof.
 have[initial[final[result[Initialize[Evaluate[Run State]]]]]]:=NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.actual_run_success.
 have[other[Other Along]]:=IMIdleOneSampleAssumptions.IMIdleOneSampleAssumptions.actual_run_and_assumptions.
 exists initial,result. split;first exact Initialize. split;first exact Run. split;first exact Along. split.
 - exact(frontend_domain NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.choices(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)initial Initialize).
 - exact(run_support NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.choices initial).
Qed.
End IMIdleOneSampleSupport.
Print Assumptions IMIdleOneSampleSupport.frontend_domain.
Print Assumptions IMIdleOneSampleSupport.run_support.
Print Assumptions IMIdleOneSampleSupport.actual_run_assumptions_and_support.
