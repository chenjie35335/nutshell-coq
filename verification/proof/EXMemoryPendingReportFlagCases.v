From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require EXMemoryPendingFlowInvariant EXMemoryPendingBackendQuiet DUTLSUReversePartialEntry DUTLSUInnerLaunchSource EXMemoryNormalPendingOwnerMinimalFacts.
Module EXMemoryPendingReportFlagCases.
Theorem next_waiting_cases q choices initial whole k states tokens stores entry labels cache query output phase previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)p1 i1 s1
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 states i1 s1):
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output ->
 (Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 1 \/Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 2) ->
 is_zero(Store.acc 1808%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 (is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false \/
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1 \/Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2).
Proof.
 move=> History Flow Pending.
 have Width:=@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.inner_width _ _ _ _ _ _ Flow.
 have Carry:=DUTLSUInnerStateFrame.DUTLSUInnerStateFrame.current_carry _ _ _ _ _ _ _ _ view after DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.InnerState.
 change(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))in Carry.
 have Busy:is_zero(Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false.
 { destruct Pending as[One|Two];rewrite -Carry;[rewrite One|rewrite Two];reflexivity. }
 have Quiet:~EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache ->is_zero(Store.acc 1808%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { move=> NoCPU. have Backend:=EXMemoryPendingBackendQuiet.EXMemoryPendingBackendQuiet.no_cpu_credit_backend_false q choices initial whole k states tokens stores entry labels cache query output _ _ _ view History NoCPU.
   rewrite DUTLSUResponseRoute.DUTLSUResponseRoute.report_fire_is_inner_response DUTLSUResponseRoute.DUTLSUResponseRoute.inner_valid_is_backend_valid Backend. reflexivity. }
 have[a[b Word]]:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.two_bits _ Width.
 destruct a,b.
 - have Next:=DUTLSUInnerStateTransition.DUTLSUInnerStateTransition.next_state view Width.
   rewrite(DUTLSUInnerStateCases.DUTLSUInnerStateCases.mode_3 view Word)in Next.
   have Idle:Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 0.
   { rewrite Carry Next. by destruct(is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view))). }
   destruct Pending as[One|Two];rewrite Idle in One||rewrite Idle in Two;discriminate.
 - have[O[NoCPU Flag]]:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.query_wait_stage _ _ _ _ _ _ Flow)Word.
   split;first exact(Quiet NoCPU). right;left;exact Word.
 - have Backend:=DUTLSUReversePartialEntry.DUTLSUReversePartialEntry.state2_stays_pending_no_response view _ _ _ after Word Pending.
   split.
   + rewrite DUTLSUResponseRoute.DUTLSUResponseRoute.report_fire_is_inner_response DUTLSUResponseRoute.DUTLSUResponseRoute.inner_valid_is_backend_valid. exact Backend.
   + right;right;exact Word.
 - have[Q[O[NoCPU Flag]]]:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.idle_stage _ _ _ _ _ _ Flow)Word.
   split;first exact(Quiet NoCPU). left.
   exact(DUTLSUInnerLaunchSource.DUTLSUInnerLaunchSource.next_busy_has_request view Word Busy).
Qed.
Print Assumptions next_waiting_cases.
End EXMemoryPendingReportFlagCases.
