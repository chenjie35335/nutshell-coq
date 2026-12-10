From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowExecution DUTMemoryRequestPipelineSuccessfulNoFault DUTMemoryRequestPipelineControl DUTLSUPFRoute.
From NutProof Require EXMemoryPendingMissNoHit DUTMemoryWalkerMissPredecessor DUTMemoryQueryCaptureIdle EXMemorySurvivingQueryHitHold EXMemorySurvivingQueryADHold DUTMemoryQueryADPredecessor.
From NutProof Require DUTMemoryDirectLaunchRun DUTMemoryQueryEmptyIdleStep DUTLSURequestIdleState.
From NutProof Require EXMemoryDirectLaunchFaultStep CSRRetainedPageFaultMissQuery CSRRetainedPageFaultQueryWords CSRPageFaultPredecessorReturn CSRPageFaultReturnMath.
Module EXMemoryQueryEmptyFaultGlobal.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem execution_query_none_word q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 query=None ->
 Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Initialize Along E Query.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output E.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output History.
 have[state[Root[QWidth[OWidth[QCredit OCredit]]]]]:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.current_credits q choices k states tokens stores entry labels cache query output Pipeline.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. injection Root as Equal. subst state.
 change(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))query)in QCredit.
 unfold EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit in QCredit. rewrite Query in QCredit.
 have Empty:is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { case Bit:(is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in QCredit;first exact Bit.
   destruct QCredit as[c Impossible]. discriminate Impossible. }
 have[bit[l[t[Word Rest]]]]:=CSRRetainedPageFaultQueryWords.CSRRetainedPageFaultQueryWords.execution_words q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output E.
 destruct bit;last exact Word. rewrite Word in Empty. discriminate Empty.
Qed.
Theorem execution_query_none_no_miss q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 query=None ->
 DUTMemoryWalkerMissPredecessor.DUTMemoryWalkerMissPredecessor.miss(Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Initialize Along E Query.
 have Word:=execution_query_none_word q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E Query.
 case Miss:(DUTMemoryWalkerMissPredecessor.DUTMemoryWalkerMissPredecessor.miss(Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have Live:=CSRRetainedPageFaultMissQuery.CSRRetainedPageFaultMissQuery.execution_miss_query_active q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E Miss.
 rewrite Word in Live. discriminate Live.
Qed.
Theorem execution_query_none_next_clear q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 query=None ->
 Store.acc 4302%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\Store.acc 4300%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=>Initialize Along E Query.
 have Word:=execution_query_none_word q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E Query.
 have NoMiss:=execution_query_none_no_miss q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E Query.
 have NotTwo:Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)<>from_nat 3 2.
 { move=>Two. rewrite Two in NoMiss. discriminate NoMiss. }
 have NoLate:=CSRPageFaultPredecessorReturn.CSRPageFaultPredecessorReturn.mode_not_return2(ActualRegisterLane.ActualRegisterLane.lane_store view)NotTwo.
 have[Need Out]:=EXMemoryWalkerPhaseValidity.EXMemoryWalkerPhaseValidity.execution_control_widths q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output E.
 have[a[b[c[Mode Good]]]]:=EXMemoryWalkerPhaseValidity.EXMemoryWalkerPhaseValidity.execution_valid_phase q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output E.
 have[State[Load[Store Hit]]]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.actual_fields view a b c Need Out Mode.
 have NoHit:DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4936_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)=false.
 { by rewrite /DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4936_0 /DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3622_0 /DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.alias_3622 view)Word. }
 have ClearLate:CSRPageFaultReturnMath.CSRPageFaultReturnMath.late_return[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)=false by rewrite(CSRPageFaultPredecessorReturn.CSRPageFaultPredecessorReturn.actual_late_response view a b c Mode).
 have[ZeroLoad ZeroStore]:=CSRPageFaultReturnMath.CSRPageFaultReturnMath.no_hit_no_late_return _ _ NoHit ClearLate.
 rewrite ZeroLoad in Load. rewrite ZeroStore in Store.
 have NextLoad:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4301 view).
 have NextStore:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4299 view).
 cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node]in NextLoad,NextStore.
 rewrite NextLoad NextStore Load Store.
 case:(is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));split;reflexivity.
Qed.
Theorem direct_launch_next_clear q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 output=None ->is_zero(Store.acc 269%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 4302%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\Store.acc 4300%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=>Initialize Along E Output CPU.
 have[Query Empty]:=EXMemoryDirectLaunchFaultStep.EXMemoryDirectLaunchFaultStep.direct_launch_query_empty q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E Output CPU.
 exact(execution_query_none_next_clear q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E Query).
Qed.
Print Assumptions execution_query_none_word.
Print Assumptions execution_query_none_no_miss.
Print Assumptions execution_query_none_next_clear.
Print Assumptions direct_launch_next_clear.
End EXMemoryQueryEmptyFaultGlobal.
