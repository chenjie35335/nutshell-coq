From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CSRNoExceptionWriterBindings MscratchWriteOwnerSignal.
From NutProof Require IMCExceptionSystemWinners IMCExceptionReferenceOriginWinning.
Module IMCExceptionWinnerPageGate.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionSystemVector.IMCExceptionSystemVector.
Import IMCExceptionSystemWinners.IMCExceptionSystemWinners.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionReferenceOriginWinning.IMCExceptionReferenceOriginWinning.
Local Opaque Store.acc TE.vtyp.
Ltac driver := apply CSRNoExceptionWriterBindings.CSRNoExceptionWriterBindings.pending;
 cbn[CSRNoExceptionWriterBindings.CSRNoExceptionWriterBindings.statements List.In];tauto.

(* Only a breakpoint can outrank instruction page fault. In this branch
   the trap-value arbitration must be inspected independently. *)
Definition breakpoint_gate (s:Store.t) (op:instruction) :=
 match op with EBREAK=>is_zero(Store.acc 43130%num s)=true | _=>True end.
Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Lemma lower n :
 dut_selected view n -> n<12 -> is_zero(Store.acc 43130%num s)=true.
Proof.
 move=>[_ Higher] Below.
 have Off:=Higher 12 Below ltac:(reflexivity).
 change(is_zero(Store.acc 43253%num s)=true)in Off.
 rewrite(guard12 view) /high in Off.
 have Raw:is_zero(Store.acc 41517%num s)=true.
 { case:(is_zero(Store.acc 41517%num s)) in Off|-*;first reflexivity. discriminate Off. }
 have Value:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left
   view 43654%num 41517%num 41543%num ltac:(driver) Raw.
 exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_ref_zero
   view 43130%num 43654%num ltac:(driver) Value).
Qed.
Theorem instruction_gate op :
 dut_selected view (priority_index op) -> breakpoint_gate s op ->
 is_zero(Store.acc 43130%num s)=true.
Proof.
 move=>Selected BP. destruct op;try exact BP;exact(lower _ Selected ltac:(reflexivity)).
Qed.
End Actual.
End IMCExceptionWinnerPageGate.
