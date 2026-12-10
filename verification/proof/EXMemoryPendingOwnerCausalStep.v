From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryNormalPendingOwnerMinimalLaunch EXMemoryNormalPendingOwnerMinimalWait MemoryProofSupportLayers EXMemoryPendingBackendQuiet.
Module EXMemoryPendingOwnerCausalStep.
Theorem advance_owned_local q choices inputs initial k older edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)tokens stores entry labels cache query output after_inputs after_states
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states after_inputs after_states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output ->
 EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.owned(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry ->
 EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.owned(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry).
Proof.
 move=> Initialize Along NoTrap Execution Flow IH BusyAfter.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Execution.
 have Carry:=DUTLSUInnerStateFrame.DUTLSUInnerStateFrame.current_carry choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older edge_inputs states after_inputs after_states view after DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.InnerState.
 change(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))in Carry.
 change(is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false)in BusyAfter.
 have Busy:is_zero(Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false.
 { rewrite -Carry. exact BusyAfter. }
 have[RawReset Reset]:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.next_busy_resets q choices inputs initial k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs view History Flow Busy.
 have Width:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.inner_width _ _ _ _ _ _ Flow).
 have Window:MemoryProofSupportLayers.MemoryProofSupportLayers.memory_window(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { case Z:(is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
   - have Word:Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0.
     { have Zero:=@is_zero_zeros _ Z. rewrite Width in Zero. exact Zero. }
     left. exact(DUTLSUInnerLaunchSource.DUTLSUInnerLaunchSource.next_busy_has_request view Word Busy).
   - right. exact Z. }

 have Prefix:EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.prefix_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)states.
 { destruct Execution;assumption. }
 have[sample[samples[future[Whole Run]]]]:=Prefix.
 have[a[b Word]]:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.two_bits _ Width.
 have Cases:Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 \/
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1 \/
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 \/
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 3.
 { destruct a,b;rewrite Word;[right;right;right|right;left|right;right;left|left];reflexivity. }
 destruct Cases as[Zero|[One|[Two|Three]]].
 - exact(EXMemoryNormalPendingOwnerMinimalLaunch.EXMemoryNormalPendingOwnerMinimalLaunch.launch_enters_owned q choices inputs initial sample samples future k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs view Whole Initialize Along Run History NoTrap RawReset Reset Flow Zero Busy).
 - have OldBusy:is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
   { rewrite One. reflexivity. }
   have[e[id[Entry[Captured[Slot WB]]]]]:=IH OldBusy.
   have[_[NoCPU Flag]]:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.query_wait_stage _ _ _ _ _ _ Flow)One.
   have Backend:=EXMemoryPendingBackendQuiet.EXMemoryPendingBackendQuiet.no_cpu_credit_backend_false q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs view History NoCPU.
   have[Metadata[NextEX NextWB]]:=EXMemoryNormalPendingOwnerMinimalWait.EXMemoryNormalPendingOwnerMinimalWait.no_backend_holds q choices inputs initial sample samples future k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs view e id 1 Whole Initialize Along Run History NoTrap RawReset Entry Captured Slot WB(or_introl erefl)One Backend.
   exists e,id. exact(conj Metadata(conj Captured(conj NextEX NextWB))).
 - have OldBusy:is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
   { rewrite Two. reflexivity. }
   have[e[id[Entry[Captured[Slot WB]]]]]:=IH OldBusy.
   have[p Partial]:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.partial_bit view.
   destruct p.
   + have[Metadata[NextEX NextWB]]:=EXMemoryNormalPendingOwnerMinimalWait.EXMemoryNormalPendingOwnerMinimalWait.partial_holds q choices inputs initial sample samples future k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs view e id Whole Initialize Along Run History NoTrap RawReset Reset Entry Captured Slot WB Two Partial.
     exists e,id. exact(conj Metadata(conj Captured(conj NextEX NextWB))).
   + case Resp:(is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
     * have RespWidth:size(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1.
       { rewrite -(DUTLSUResponseRoute.DUTLSUResponseRoute.inner_valid_is_backend_valid view)(DUTLSUResponseRoute.DUTLSUResponseRoute.alias_44946 view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
       have Backend:Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
       { have Zero:=@is_zero_zeros _ Resp. rewrite RespWidth in Zero. exact Zero. }
       have[Metadata[NextEX NextWB]]:=EXMemoryNormalPendingOwnerMinimalWait.EXMemoryNormalPendingOwnerMinimalWait.no_backend_holds q choices inputs initial sample samples future k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs view e id 2 Whole Initialize Along Run History NoTrap RawReset Entry Captured Slot WB(or_intror(or_introl erefl))Two Backend.
       exists e,id. exact(conj Metadata(conj Captured(conj NextEX NextWB))).
     * have Idle:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.full_response_next_idle view Two Partial Resp.
       rewrite Idle in Busy. discriminate Busy.
 - have Idle:=DUTLSExecPartialResponse.DUTLSExecPartialResponse.partial_slot_next_idle view Three.
   rewrite Idle in Busy. discriminate Busy.
Qed.
Print Assumptions advance_owned_local.
Theorem advance_owned_or_local_trap q choices inputs initial k older edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)tokens stores entry labels cache query output after_inputs after_states
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states after_inputs after_states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output ->
 EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.owned(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry ->
 EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.owned(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry) \/
 (is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 MemoryProofSupportLayers.MemoryProofSupportLayers.memory_window(ActualRegisterLane.ActualRegisterLane.lane_store view) /\
 is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true).
Proof.
 move=>Initialize Along Execution Flow IH.
 case NoTrap:(is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - left. exact(advance_owned_local q choices inputs initial k older edge_inputs states view tokens stores entry labels cache query output after_inputs after_states after Initialize Along NoTrap Execution Flow IH).
 - case BusyAfter:(is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after))).
   + left. move=>Busy. rewrite BusyAfter in Busy. discriminate Busy.
   + right. split;first exact Logic.eq_refl.
     have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Execution.
     have Carry:=DUTLSUInnerStateFrame.DUTLSUInnerStateFrame.current_carry choices _ _ _ _ _ _ _ view after DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.InnerState.
     cbn[DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.reg]in Carry.
     have Busy:is_zero(Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false by rewrite -Carry.
     have[RawReset Reset]:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.next_busy_resets q choices inputs initial k states tokens stores entry labels cache query output _ _ _ view History Flow Busy.
     split;last exact RawReset.
     case Zero:(is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
     * have Width:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.inner_width _ _ _ _ _ _ Flow).
       have Word:Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0.
       { have Equal:=@is_zero_zeros _ Zero. rewrite Width in Equal. exact Equal. }
       left. exact(DUTLSUInnerLaunchSource.DUTLSUInnerLaunchSource.next_busy_has_request view Word Busy).
     * right. exact Zero.
Qed.
Print Assumptions advance_owned_or_local_trap.
End EXMemoryPendingOwnerCausalStep.
