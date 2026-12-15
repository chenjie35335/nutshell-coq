From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require LSUExceptionSameOwnerClear CSRExceptionPayloadPorts.
From NutProof Require IMCExceptionSystemWinners.
Module IMCExceptionLSUWinners.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionSystemWinners.IMCExceptionSystemWinners.
Local Opaque TE.vtyp Store.acc.

Section EX.
Context {choices k states previous inputs}
 (view:edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states)
 tokens stores owner
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 (Slot:EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner).
Local Notation d := (lane_store view).
Hypothesis FU:Store.acc 7967%num d=from_nat 3 1.

(* All carried instruction faults, including access and illegal
   instruction, are excluded by this very owner's LSU decode. *)
Theorem local_prefix : carried_clear view /\ calls_clear view.
Proof.
 have Payload:=LSUExceptionSameOwnerClear.LSUExceptionSameOwnerClear.same_owner_exception_payload_clear
   choices k states tokens stores previous inputs view owner History Slot FU.
 have Ports:=CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.actual_sources view Payload.
 have P15:=Ports 15 Logic.eq_refl. cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in P15.
 have P13:=Ports 13 Logic.eq_refl. cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in P13.
 have P14:=Ports 14 Logic.eq_refl. cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in P14.
 have P3:=Ports 3 Logic.eq_refl. cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in P3.
 have P12:=Ports 12 Logic.eq_refl. cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in P12.
 have P7:=Ports 7 Logic.eq_refl. cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in P7.
 have P6:=Ports 6 Logic.eq_refl. cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in P6.
 have P4:=Ports 4 Logic.eq_refl. cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in P4.
 unfold carried_clear,calls_clear.
 split.
 - split;first by rewrite P15.
   split;first by rewrite P13.
   split;first by rewrite P14.
   split;first by rewrite P3.
   by rewrite P12.
 - split;first by rewrite P7.
   split;first by rewrite P6.
   by rewrite P4.
Qed.

Theorem bad_load :
 Store.acc 44972%num d=[::true] -> Store.acc 44971%num d=[::false] ->
 Store.acc 42038%num d=[::true] /\ dut_selected view 4.
Proof. have [C A]:=local_prefix. exact(load_selected view FU C A). Qed.
Theorem bad_store :
 Store.acc 44971%num d=[::true] ->
 Store.acc 42038%num d=[::true] /\ dut_selected view 5.
Proof. have [C A]:=local_prefix. exact(store_selected view FU C A). Qed.
End EX.
End IMCExceptionLSUWinners.
