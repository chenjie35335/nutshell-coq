From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryRequestPipelineHistory EXMemoryReportJointHistory DUTLSURequestOwner DUTMemoryRequestPipelineInitialFaultClear DUTLSUPFRoute DUTLSUStateInitialization DUTLSUInnerStateWidth EXWBCheckerTokenHistory DUTMemoryReportRequestOwner DUTLSUInnerLaunchSource.
Module EXMemoryPendingControlInitial.
Theorem first_physical_control choices initial_inputs initial k inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] /\
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false] /\
 Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 3554%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 Store.acc 269%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false;false].
Proof.
 move=> Initialize.
 have Outer:=DUTLSUStateInitialization.DUTLSUStateInitialization.first_edge_idle choices initial_inputs initial(LoFormalExpr.LoFormalExpr.Cycle k)inputs states view Initialize.
 have Inner:=DUTLSUInnerStateFrame.DUTLSUInnerStateFrame.first_edge_idle choices initial_inputs initial(LoFormalExpr.LoFormalExpr.Cycle k)inputs states view Initialize.
 have Query:=DUTMemoryRequestPipelineFrame.DUTMemoryRequestPipelineFrame.first_edge_idle choices initial_inputs initial(LoFormalExpr.LoFormalExpr.Cycle k)inputs states view DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.Query Initialize.
 have Output:=DUTMemoryRequestPipelineFrame.DUTMemoryRequestPipelineFrame.first_edge_idle choices initial_inputs initial(LoFormalExpr.LoFormalExpr.Cycle k)inputs states view DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.Output Initialize.
 have[RawLoad RawStore]:=DUTMemoryRequestPipelineInitialFaultClear.DUTMemoryRequestPipelineInitialFaultClear.first_fault_clear choices initial_inputs initial(LoFormalExpr.LoFormalExpr.Cycle k)inputs states view Initialize.
 have Load:Store.acc 3643%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_3643 view)RawLoad.
 have Store:Store.acc 3642%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_3642 view)RawStore.
 have PF:=DUTLSUPFRoute.DUTLSUPFRoute.clear_route view Load Store.
 have Valid:=EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.first_slot_validity choices initial_inputs initial k inputs states view Initialize.
 have NoRequest:is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { case Active:(is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   have[id Slot]:=DUTLSURequestOwner.DUTLSURequestOwner.idle_request_has_ex_owner view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens Valid Outer Active.
   discriminate Slot. }
 have NoCPU:Store.acc 269%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { rewrite(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.output_source view).
   case:(is_zero(Store.acc 3707%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
   - by rewrite Output.
   - exact(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.fit_one_zero _ NoRequest). }
 have NextIdle:is_zero(Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true.
 { case Busy:(is_zero(Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));first reflexivity.
   have Active:=DUTLSUInnerLaunchSource.DUTLSUInnerLaunchSource.next_busy_has_request view Inner Busy. rewrite NoRequest in Active. discriminate Active. }
 have Width:=DUTLSUInnerStateWidth.DUTLSUInnerStateWidth.next_width_two view.
 have NextZeros:=is_zero_zeros NextIdle. rewrite Width in NextZeros.
 repeat split;assumption.
Qed.
Theorem first_ghosts_remain_empty choices initial_inputs initial k inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens None=None /\
 EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens None=None /\
 EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)None None=None.
Proof.
 move=> Initialize.
 have[Outer[Inner[Query[Output[PF[NoRequest[NoCPU NextIdle]]]]]]]:=first_physical_control choices initial_inputs initial k inputs states view Initialize.
 have CaptureOff:(~~is_zero(Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store view))||~~is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=false.
 { case Test:(~~is_zero(Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store view))||~~is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
   have Active:=DUTMemoryReportRequestOwner.DUTMemoryReportRequestOwner.capture_has_request view Test. rewrite NoRequest in Active. discriminate Active. }
 have QueryOff:is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { case Test:(is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   have Active:=DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.query_capture_has_cpu_request view Test. rewrite NoRequest in Active. discriminate Active. }
 have OutputOff:is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { case Test:(is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   have Active:=DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.output_capture_needs_query view Test. rewrite Query in Active. discriminate Active. }
 split.
 - unfold EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance. case:(is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
   case Read:(is_zero(Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));case Write:(is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));rewrite Read Write in CaptureOff;try discriminate CaptureOff;reflexivity.
 - split.
   + unfold EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query. rewrite QueryOff. by case:(is_zero(Store.acc 3566%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))).
   + unfold EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output. rewrite OutputOff. by case:(is_zero(Store.acc 3554%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))).
Qed.
Print Assumptions first_physical_control.
Print Assumptions first_ghosts_remain_empty.
End EXMemoryPendingControlInitial.
