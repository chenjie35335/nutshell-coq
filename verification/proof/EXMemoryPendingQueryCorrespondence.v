From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require EXMemoryRequestPipelineTrace ActualResetInputWidth DUTLSUSATPRoute DUTMemoryRequestReportCapture EXMemoryPendingBusyPipelineStep.
Module EXMemoryPendingQueryCorrespondence.
Definition corresponds(entry:option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture)(query:option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture):Prop:=
 forall c,query=Some c ->exists e,entry=Some e /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_ex_token c /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle c /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store c.
Theorem next_query_reset_clear q choices initial whole k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)c:
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query=Some c ->
 is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> History Recorded.
 unfold EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query in Recorded.
 case NextFlag:(is_zero(Store.acc 3566%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))in Recorded;first discriminate Recorded.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have[state[Root[Width Rest]]]:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.current_credits _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. injection Root as Same. subst state.
 have Next:=DUTMemoryRequestPipelineTransition.DUTMemoryRequestPipelineTransition.query_next_state view Width.
 have Reset107:is_zero(Store.acc 107%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { case Reset:(is_zero(Store.acc 107%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next;first exact Reset.
   rewrite Next in NextFlag. discriminate NextFlag. }
 have Current:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have RawWidth:=ActualResetInputWidth.ActualResetInputWidth.reached_reset_width _ _ _ _ _ Current.
 have Alias:=DUTLSUSATPRoute.DUTLSUSATPRoute.alias_107 view.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ RawWidth)in Alias.
 rewrite Alias in Reset107.
 exact Reset107.
Qed.
Theorem busy_preserves_correspondence q choices initial whole k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states):
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 corresponds entry query ->
 corresponds(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry)
 (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query).
Proof.
 move=> History Busy IH c Recorded.
 have Reset:=next_query_reset_clear q choices initial whole k states tokens stores entry labels cache query output phase previous edge_inputs view c History Recorded.
 have[Request[Capture[Metadata Query]]]:=EXMemoryPendingBusyPipelineStep.EXMemoryPendingBusyPipelineStep.busy_preserves_pending_query view k tokens entry query Busy.
 rewrite Query in Recorded.
 case Valid:(is_zero(Store.acc 3566%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))in Recorded;first discriminate Recorded.
 have[e[Entry Rest]]:=IH c Recorded.
 exists e. split;last exact Rest.
 rewrite Metadata Reset. exact Entry.
Qed.
Print Assumptions next_query_reset_clear.
Print Assumptions busy_preserves_correspondence.
End EXMemoryPendingQueryCorrespondence.
