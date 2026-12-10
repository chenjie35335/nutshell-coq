From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require DUTMemoryReportCapture EXMemoryReportJointHistory.
Module DUTMemoryReportAddressOwnerStep.
Definition captured_address(e:EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture):bits:=
 LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 103%num(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e)).
Definition correspondence(value:bits)(entry:option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture):Prop:=
 forall e,entry=Some e ->value=captured_address e.
Local Opaque LoCircuit.LoCircuit.fit.
Theorem next_owner_address {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k tokens entry:
 correspondence(Store.acc 9%num(ActualRegisterLane.ActualRegisterLane.lane_store view))entry ->
 correspondence(Store.acc 9%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry).
Proof.
 move=>Old. unfold correspondence. move=>e.
 unfold EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance.
 case Normal:(is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last discriminate.
 have[Address _]:=DUTMemoryReportCapture.DUTMemoryReportCapture.actual_payload_capture view Normal.
 case Read:(is_zero(Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - case Write:(is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
   + move=>Same. have Value:=Old e Same. rewrite Address Read Write Value. unfold captured_address. by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
   + move=>Same. inversion Same;subst e. cbn[captured_address EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store]. by rewrite Address Read Write.
 - move=>Same. inversion Same;subst e. cbn[captured_address EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store]. by rewrite Address Read.
Qed.
Print Assumptions next_owner_address.
End DUTMemoryReportAddressOwnerStep.
