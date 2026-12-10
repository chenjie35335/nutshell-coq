From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require LoadBackendReportData LoadDataQueueContents MemoryQueueAcceptedReportConditions DUTLSUResponseRoute DUTLoadResultRoute.
Module LoadAcceptedRawResponse.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module Data:=LoadDataQueueContents.LoadDataQueueContents.
Module D:=DUTLoadResultRoute.DUTLoadResultRoute.
Definition accepted_result store payload:=
 if is_zero(Store.acc 44996%num store)then
 if is_zero(Store.acc 44998%num store)then
 if is_zero(Store.acc 45304%num store)then payload else C.fit(Fuint 64)(Store.acc 45303%num store)
 else C.fit(Fuint 64)(Store.acc 44935%num store)
 else C.fit(Fuint 64)(zext 63(Store.acc 44995%num store)).
Theorem accepted_payload choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(response:V.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 9358%num(A.lane_store response))=false ->
 Data.payload(V.view_state response)=C.fit(Fuint 64)(Store.acc 1064%num(A.lane_store response)) /\
 is_zero(Store.acc 1808%num(A.lane_store response))=false /\
 is_zero(Store.acc 13%num(A.lane_store response))=false /\
 is_zero(Store.acc 1068%num(A.lane_store response))=false.
Proof.
 move=>Accepted.
 have[Response Read]:=MemoryQueueAcceptedReportConditions.MemoryQueueAcceptedReportConditions.accepted_conditions Q.LoadQueue choices p0 p1 older i0 s0 i1 s1 before response Accepted.
 cbn zeta in Response,Read.
 have Backend:=Response.
 rewrite(DUTLSUResponseRoute.DUTLSUResponseRoute.report_fire_is_inner_response response)(DUTLSUResponseRoute.DUTLSUResponseRoute.inner_valid_is_backend_valid response)in Backend.
 split.
 - unfold Data.payload. by rewrite(LoadBackendReportData.LoadBackendReportData.actual_report_cases response)Response Read P.fit_idempotent.
 - exact(conj Response(conj Read Backend)).
Qed.
Theorem accepted_route choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(response:V.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 9358%num(A.lane_store response))=false ->
 D.selected_data(A.lane_store response)=accepted_result(A.lane_store response)(Data.payload(V.view_state response)).
Proof.
 move=>Accepted. have[Payload _]:=accepted_payload choices p0 p1 older i0 s0 i1 s1 before response Accepted.
 unfold D.selected_data,accepted_result. by rewrite -Payload.
Qed.
(* This is an actual branch classification, not a caller FU/capture cut.
   On the full route, the accepted FIFO payload is exactly the FU1 data. *)
Theorem accepted_next_wb_cases choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:V.edge_view choices p0 older i0 s0)(response:V.edge_view choices p1 s0 i1 s1)(writeback:V.edge_view choices p2 s1 i2 s2):
 is_zero(Store.acc 9358%num(A.lane_store response))=false ->
 is_zero(Store.acc 8256%num(A.lane_store response))=true \/
 Store.acc 7967%num(A.lane_store response)<>from_nat 3 1 \/
 Store.acc 8025%num(A.lane_store writeback)=accepted_result(A.lane_store response)(Data.payload(V.view_state response)).
Proof.
 move=>Accepted.
 case Capture:(is_zero(Store.acc 8256%num(A.lane_store response)));first by left.
 right. case FU:(Store.acc 7967%num(A.lane_store response)==from_nat 3 1).
 - move/eqP:FU=>FU. right.
   have Result:=D.actual_fu1_writeback choices p1 p2 s0 i1 s1 i2 s2 response writeback Capture FU.
   by rewrite Result(accepted_route choices p0 p1 older i0 s0 i1 s1 before response Accepted).
 - left. move=>Same. have Eq:Store.acc 7967%num(A.lane_store response)==from_nat 3 1 by apply/eqP;exact Same.
   by rewrite Eq in FU.
Qed.
Print Assumptions accepted_next_wb_cases.
End LoadAcceptedRawResponse.
