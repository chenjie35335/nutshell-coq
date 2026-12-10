From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require LSUExceptionCapturedFU DUTLSUClassNonzero DUTQueueNoSecondCapture.
Module LSUExceptionSameOwnerClear.
Theorem same_owner_exception_payload_clear choices k states tokens stores previous inputs
 (current:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store current)=from_nat 3 1 ->
 forall field,field<16 ->Store.acc(CSRExceptionEXHistory.CSRExceptionEXHistory.sink field)(ActualRegisterLane.ActualRegisterLane.lane_store current)=[::false].
Proof.
 move=>History Slot CurrentFU.
 have[issue[enqueue[second[source[At[Issue[Earlier[Capture[Word[Function[FU Payload]]]]]]]]]]]:=LSUExceptionCapturedFU.LSUExceptionCapturedFU.same_history_captured_fu choices k states tokens stores previous inputs current owner History Slot.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first choices enqueue second source Capture.
 subst second. have Saved:=Capture.
 destruct Capture as[older[source_inputs[source_states[origins[source_view[SourceHistory[Same Rest]]]]]]]. subst source.
 have SourceFU:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view))=from_nat 3 1 by rewrite -FU CurrentFU.
 have InputsClear:=DUTLSUClassNonzero.DUTLSUClassNonzero.actual_inputs_clear_from_fu source_view SourceFU.
 move=>field Field. rewrite(Payload field Field)(InputsClear field Field). reflexivity.
Qed.
Print Assumptions same_owner_exception_payload_clear.
End LSUExceptionSameOwnerClear.
