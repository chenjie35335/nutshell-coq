From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRRetainedPageFaultMissStep CSRRetainedPageFaultNonLSU EXMemoryPendingMissNoHit EXMemoryWalkerPhaseValidity DUTMemoryRequestPipelineInitialFaultClear CSRRetainedPageFaultQueryProtocol CSRRetainedPageFaultQueryWords CSRRetainedPageFaultIdleHit CSRRetainedPageFaultQueryHoldControl CSRRetainedPageFaultMissHistory.
Module CSRRetainedPageFaultMissQuery.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem execution_miss_query_active q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 DUTMemoryWalkerMissPredecessor.DUTMemoryWalkerMissPredecessor.miss(Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Initialize Along E.
 induction E as[initial_inputs first_inputs first_states first_view First Prefix FirstHistory|n older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Prior IH Prefix NextHistory];move=>Miss.
 - have Idle:=DUTMemoryRequestPipelineInitialFaultClear.DUTMemoryRequestPipelineInitialFaultClear.first_register_zero choices initial_inputs initial _ first_inputs first_states first_view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState First.
   rewrite Idle in Miss. discriminate Miss.
 - have[Need Out]:=EXMemoryWalkerPhaseValidity.EXMemoryWalkerPhaseValidity.execution_control_widths q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n older i0 s0 v0 tokens stores entry labels cache query output Prior.
   have[a[b[c[Mode Good]]]]:=EXMemoryWalkerPhaseValidity.EXMemoryWalkerPhaseValidity.execution_valid_phase q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n older i0 s0 v0 tokens stores entry labels cache query output Prior.
   have Carry:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices _ _ _ _ _ _ _ v0 v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState.
   have NextMiss:DUTMemoryWalkerMissPredecessor.DUTMemoryWalkerMissPredecessor.miss(Store.acc 4298%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)))=true by rewrite -Carry.
   have Cases:=DUTMemoryWalkerMissPredecessor.DUTMemoryWalkerMissPredecessor.actual_next_miss_predecessor v0 a b c Need Out Mode Good NextMiss.
   have Before:
    is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false /\
    is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=true /\
    Store.acc 4302%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=[::false] /\
    Store.acc 4300%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=[::false].
   { destruct Cases as[OldMiss|[Idle NoHit]].
     - have Active:=IH OldMiss.
       have Hit:=CSRRetainedPageFaultMissHistory.CSRRetainedPageFaultMissHistory.execution_miss_no_hit q choices inputs initial n older i0 s0 v0 tokens stores entry labels cache query output Initialize Along Prior OldMiss.
       have[Load Store]:=CSRRetainedPageFaultMissHistory.CSRRetainedPageFaultMissHistory.execution_miss_faults_clear q choices inputs initial n older i0 s0 v0 tokens stores entry labels cache query output Initialize Along Prior OldMiss.
       exact(conj Active(conj Hit(conj Load Store))).
     - have Active:=CSRRetainedPageFaultQueryProtocol.CSRRetainedPageFaultQueryProtocol.idle_next_miss_query_active v0 Need Out Idle NextMiss.
       have[bit[l[t[Q[Load Store]]]]]:=CSRRetainedPageFaultQueryWords.CSRRetainedPageFaultQueryWords.execution_words q choices inputs initial n older i0 s0 v0 tokens stores entry labels cache query output Prior.
       have FaultFalse:l=false /\ t=false.
       { destruct l,t.
         - exfalso. have Hit:=CSRRetainedPageFaultIdleHit.CSRRetainedPageFaultIdleHit.execution_idle_fault_hit q choices inputs initial n older i0 s0 v0 tokens stores entry labels cache query output Initialize Along Prior Idle (or_introl Load)Active. rewrite NoHit in Hit. discriminate Hit.
         - exfalso. have Hit:=CSRRetainedPageFaultIdleHit.CSRRetainedPageFaultIdleHit.execution_idle_fault_hit q choices inputs initial n older i0 s0 v0 tokens stores entry labels cache query output Initialize Along Prior Idle (or_introl Load)Active. rewrite NoHit in Hit. discriminate Hit.
         - exfalso. have Hit:=CSRRetainedPageFaultIdleHit.CSRRetainedPageFaultIdleHit.execution_idle_fault_hit q choices inputs initial n older i0 s0 v0 tokens stores entry labels cache query output Initialize Along Prior Idle (or_intror Store)Active. rewrite NoHit in Hit. discriminate Hit.
         - split;reflexivity. }
       destruct FaultFalse as[L S]. subst l t. exact(conj Active(conj NoHit(conj Load Store))). }
   destruct Before as[Active[NoHit[Load Store]]].
   have Live:=CSRRetainedPageFaultQueryWords.CSRRetainedPageFaultQueryWords.active_query_word q choices inputs initial n older i0 s0 v0 tokens stores entry labels cache query output Prior Active.
   have Phase:exists mode,List.In mode[::0;1;2] /\ Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=from_nat 3 mode.
   { destruct Cases as[OldMiss|[Idle Hit]];last by exists 0;split;[left|].
     rewrite Mode in OldMiss. destruct a,b,c;try discriminate OldMiss;first by exists 1;split;[right;left|].
     by exists 2;split;[right;right;left|]. }
   destruct Phase as[mode[Member State]].
   have Allowed:List.In mode[::0;1;2;3;5;6;7] by cbn[List.In]in Member |- *;tauto.
   have Drop:=CSRRetainedPageFaultQueryHoldControl.CSRRetainedPageFaultQueryHoldControl.no_hit_non_return_query_hold v0 mode Allowed State NoHit ltac:(by rewrite Load)ltac:(by rewrite Store).
   have Reset:is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=true.
   { have Next:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value v0 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4297 v0).
     cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node]in Next.
     case R:(is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)));first reflexivity.
     rewrite Next R in NextMiss. discriminate NextMiss. }
   have NextLive:=CSRRetainedPageFaultQueryProtocol.CSRRetainedPageFaultQueryProtocol.query_live_next v0 Live Drop(CSRRetainedPageFaultQueryHoldControl.CSRRetainedPageFaultQueryHoldControl.query_reset_off v0 Reset).
   by rewrite(DUTMemoryRequestPipelineFrame.DUTMemoryRequestPipelineFrame.current_carry choices _ _ _ _ _ _ _ v0 v1 DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.Query)NextLive.
Qed.
Print Assumptions execution_miss_query_active.
End CSRRetainedPageFaultMissQuery.
