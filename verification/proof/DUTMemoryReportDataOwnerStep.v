From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require DUTMemoryReportCapture EXMemoryReportJointHistory.
Module DUTMemoryReportDataOwnerStep.
Definition captured_data(e:EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture):bits:=
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 95%num(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e)).
(* A read capture does not overwrite data7. The invariant deliberately makes no
   data claim for a read owner; resets have no owner. *)
Definition correspondence(value:bits)(entry:option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture):Prop:=
 forall e,entry=Some e ->EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e=true ->value=captured_data e.
Local Opaque LoCircuit.LoCircuit.fit.
Theorem next_owner_data {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k tokens entry:
 correspondence(Store.acc 7%num(ActualRegisterLane.ActualRegisterLane.lane_store view))entry ->
 correspondence(Store.acc 7%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry).
Proof.
 move=> Old. unfold correspondence. move=> e.
 unfold EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance.
 case Normal:(is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last discriminate.
 have[_ Data]:=DUTMemoryReportCapture.DUTMemoryReportCapture.actual_payload_capture view Normal.
 case Read:(is_zero(Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - case Write:(is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
   + move=> Same Kind. have OldValue:=Old e Same Kind.
     rewrite Data Write OldValue. unfold captured_data.
     by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
   + move=> Same Kind. inversion Same;subst e.
     cbn[captured_data EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store].
     by rewrite Data Write.
 - move=> Same Kind. inversion Same;subst e. discriminate Kind.
Qed.
Print Assumptions next_owner_data.
End DUTMemoryReportDataOwnerStep.
