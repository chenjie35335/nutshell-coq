From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require EXMemoryPendingFlowInvariant EXMemoryPendingBackendQuiet EXMemoryQueryCaptureCacheExclusion DUTMemoryQuietBusyState DUTMemoryDirectLaunchRun DUTMemoryPendingResetEquality DUTMemoryQueryAlreadyOutRun DUTMemoryQueryAlreadyOutStep.
Module EXMemoryPendingEmptyBusyFlowStep.
Lemma two_bits(word:bits):size word= 2 ->exists a b,word=[::a;b].
Proof.
 move=> Width. destruct word as[|a rest];first discriminate Width.
 destruct rest as[|b tail];first discriminate Width.
 destruct tail as[|c tail];last discriminate Width.
 exists a,b. reflexivity.
Qed.
Theorem empty_busy_preserves_flow q choices initial whole k states tokens stores entry labels cache query output phase previous inputs after_phase after_inputs after_states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices after_phase states after_inputs after_states):
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output ->
 is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->query=None ->output=None ->~EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry)
 (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache)
 (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query)
 (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)query output).
Proof.
 move=> History Old Busy QueryEmpty OutputEmpty NoCPU.
 have[Request[Capture[Metadata QueryStep]]]:=EXMemoryPendingBusyPipelineStep.EXMemoryPendingBusyPipelineStep.busy_preserves_pending_query view k tokens entry query Busy.
 have CPUZero:is_zero(Store.acc 269%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { case Active:(is_zero(Store.acc 269%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   have[Req Rest]:=DUTMemoryDirectLaunchRun.DUTMemoryDirectLaunchRun.output_none_cpu_selects_direct q choices initial whole k states tokens stores entry labels cache query output phase previous inputs view History OutputEmpty Active.
   rewrite Request in Req. discriminate Req. }
 have NoCPUNext:=EXMemoryQueryCaptureCacheExclusion.EXMemoryQueryCaptureCacheExclusion.no_new_cpu_credit q choices initial whole k states tokens stores entry labels cache query output phase previous inputs view History NoCPU CPUZero.
 have Backend:=EXMemoryPendingBackendQuiet.EXMemoryPendingBackendQuiet.no_cpu_credit_backend_false q choices initial whole k states tokens stores entry labels cache query output phase previous inputs view History NoCPU.
 have QueryNext:EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query=None.
 { rewrite QueryStep QueryEmpty.
   case(is_zero(Store.acc 3566%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));reflexivity. }
 have OutputNext:EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)query output=None.
 { unfold EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output. rewrite QueryEmpty OutputEmpty.
   case(is_zero(Store.acc 3554%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));first reflexivity.
   case(is_zero(Store.acc 3724%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));reflexivity. }
 have InnerCarry:=DUTLSUInnerStateFrame.DUTLSUInnerStateFrame.current_carry choices phase after_phase previous inputs states after_inputs after_states view after DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.InnerState.
 change(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))in InnerCarry.
 have FlagCarry:=DUTMemoryQueryAlreadyOutCarry.DUTMemoryQueryAlreadyOutCarry.current_carry choices phase after_phase previous inputs states after_inputs after_states view after DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut.
 change(Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 3542%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))in FlagCarry.
 have Width:=@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.inner_width _ _ _ _ _ _ Old.
 change(size(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2)in Width.
 have Modes:Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1 \/Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 \/Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 3.
 { have[a[b Word]]:=two_bits _ Width. destruct a,b.
   - right;right;exact Word.
   - left;exact Word.
   - right;left;exact Word.
   - rewrite Word in Busy. discriminate Busy. }
 have FlagNeeded:(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 0 \/Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 1 \/Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 3)->Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
 { move=> Need. destruct Modes as[Mode1|[Mode2|Mode3]].
   - have[O[NC Flag]]:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.query_wait_stage _ _ _ _ _ _ Old)Mode1.
     have Next:=DUTMemoryQueryAlreadyOutRun.DUTMemoryQueryAlreadyOutRun.query_none_false_next_false q choices initial whole k states tokens stores entry labels cache query output phase previous inputs view History QueryEmpty Flag.
     rewrite FlagCarry. exact Next.
   - have Next:=DUTMemoryQuietBusyState.DUTMemoryQuietBusyState.mode2_no_backend_next view Mode2 Backend.
     rewrite -InnerCarry in Next.
     case Reset:(is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next.
     + destruct Need as[Need|[Need|Need]];rewrite Next in Need;discriminate Need.
     + have QueryReset:is_zero(Store.acc 107%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
       { rewrite -(DUTMemoryPendingResetEquality.DUTMemoryPendingResetEquality.cache_query_reset view)(DUTMemoryPendingResetEquality.DUTMemoryPendingResetEquality.cache_inner_reset view). exact Reset. }
       rewrite FlagCarry(DUTMemoryQueryAlreadyOutStep.DUTMemoryQueryAlreadyOutStep.actual_next_flag view)QueryReset. reflexivity.
   - have[Q[O[NC Flag]]]:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.partial_stage _ _ _ _ _ _ Old)Mode3.
     have Next:=DUTMemoryQueryAlreadyOutRun.DUTMemoryQueryAlreadyOutRun.query_none_false_next_false q choices initial whole k states tokens stores entry labels cache query output phase previous inputs view History QueryEmpty Flag.
     rewrite FlagCarry. exact Next. }
 constructor.
 - exact(DUTLSUInnerStateWidth.DUTLSUInnerStateWidth.current_width_two choices phase after_phase previous inputs states after_inputs after_states view after).
 - exact(DUTMemoryQueryAlreadyOutCarry.DUTMemoryQueryAlreadyOutCarry.current_width choices phase after_phase previous inputs states after_inputs after_states view after DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut).
 - move=> c At. rewrite QueryNext in At. discriminate At.
 - move=> c At. rewrite OutputNext in At. discriminate At.
 - left. exact QueryNext.
 - move=> c At. rewrite QueryNext in At. discriminate At.
 - move=> c At. rewrite OutputNext in At. discriminate At.
 - move=> CPU. exact(False_rect _(NoCPUNext CPU)).
 - move=> Mode. split;first exact QueryNext. split;first exact OutputNext. split;first exact NoCPUNext.
   exact(FlagNeeded(or_introl Mode)).
 - move=> Mode. split;first exact QueryNext. split;first exact OutputNext. split;first exact NoCPUNext.
   exact(FlagNeeded(or_intror(or_intror Mode))).
 - move=> Mode. split;first exact OutputNext. split;first exact NoCPUNext.
   exact(FlagNeeded(or_intror(or_introl Mode))).
 - move=> c At. rewrite QueryNext in At. discriminate At.
Qed.
Print Assumptions empty_busy_preserves_flow.
End EXMemoryPendingEmptyBusyFlowStep.
