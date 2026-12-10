From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require EXMemoryRequestPipelineTrace ActualResetInputWidth DUTLSUSATPRoute DUTMemoryRequestReportCapture.
Module EXMemoryPendingQueryCapture.
Theorem fresh_query_same_report_capture q choices initial whole k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states) c:
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query=Some c ->
 exists e,EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry=Some e /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_ex_token c /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle c /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store c.
Proof.
 move=> History Capture Recorded.
 unfold EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query in Recorded.
 case NextFlag:(is_zero(Store.acc 3566%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))in Recorded;first discriminate Recorded.
 change ((if is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then query else Some(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.Capture k(ActualRegisterLane.ActualRegisterLane.lane_store view)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens)))=Some c) in Recorded.
 rewrite Capture in Recorded. inversion Recorded;subst c.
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
 have Request:=DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.query_capture_has_cpu_request view Capture.
 have Captures:=DUTMemoryRequestReportCapture.DUTMemoryRequestReportCapture.request_has_capture view Request.
 unfold EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance. rewrite Reset107.
 case Read:(is_zero(Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Captures |- *;
 case Write:(is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Captures |- *;cbn in Captures;try discriminate Captures;
 eexists;repeat split;reflexivity.
Qed.
Print Assumptions fresh_query_same_report_capture.
End EXMemoryPendingQueryCapture.
