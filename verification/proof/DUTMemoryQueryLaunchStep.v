From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTMemoryQueryLaunchControls DUTLSURequestIdleState DUTLSUInnerStateCases DUTLSUInnerStateTransition DUTLSUInnerStateWidth EXMemoryRequestPipelineTrace.
Module DUTMemoryQueryLaunchStep.
Lemma capture_next_inner_at_width {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 size(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 ->
 is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 2 1 else from_nat 2 0.
Proof.
 move=> Width Active.
 have Request:=DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.query_capture_has_cpu_request view Active.
 have Idle:=DUTLSURequestIdleState.DUTLSURequestIdleState.request_requires_idle_state view Request.
 have Word:Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0.
 { have Zero:=@is_zero_zeros _ Idle. rewrite Width in Zero. exact Zero. }
 have[First Other]:=DUTMemoryQueryLaunchControls.DUTMemoryQueryLaunchControls.capture_launch_controls view Active.
 have Cases:=DUTLSUInnerStateCases.DUTLSUInnerStateCases.mode_0 view Word.
 rewrite First Other in Cases.
 have Next:=DUTLSUInnerStateTransition.DUTLSUInnerStateTransition.next_state view Width.
 rewrite Cases in Next. exact Next.
Qed.
Theorem clocked_capture_next_inner choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 2 1 else from_nat 2 0.
Proof.
 move=> Active.
 have Width:=DUTLSUInnerStateWidth.DUTLSUInnerStateWidth.current_width_two choices p0 p1 older i0 s0 i1 s1 before view.
 exact(capture_next_inner_at_width view Width Active).
Qed.
Lemma history_inner_width q choices k states tokens stores entry labels cache query output:
 EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.history q choices k states tokens stores entry labels cache query output ->
 exists state,LoCircuit.LoCircuit.state_at [::]states=Some state /\size(Store.acc 45243%num(LoCircuit.LoCircuit.current_values state))= 2.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 History IH Evaluate].
 - exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   have Zero:=DUTLSUInnerStateFrame.DUTLSUInnerStateFrame.first_edge_idle choices initial_inputs initial(LoFormalExpr.LoFormalExpr.Cycle k)inputs states view Initialize.
   change(size(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2).
   rewrite Zero. reflexivity.
 - exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1). split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root v1).
   exact(DUTLSUInnerStateWidth.DUTLSUInnerStateWidth.current_width_two choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1).
Qed.
Theorem trace_capture_next_inner q choices initial whole k states tokens stores entry labels cache query output phase previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 2 1 else from_nat 2 0.
Proof.
 move=> History Active.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have[state[Root Width]]:=history_inner_width _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. injection Root as Same. subst state.
 exact(capture_next_inner_at_width view Width Active).
Qed.
Print Assumptions clocked_capture_next_inner.
Print Assumptions trace_capture_next_inner.
End DUTMemoryQueryLaunchStep.
