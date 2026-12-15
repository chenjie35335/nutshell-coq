From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMCExceptionEventHistory IMCExceptionMemoryOwner IMCExceptionReferenceOriginRows.
Module IMCExceptionEventTransition.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionEventHistory.IMCExceptionEventHistory.
Import IMCExceptionReferenceOriginRows.IMCExceptionReferenceOriginRows.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionQueueReference.IMCExceptionQueueReference.
Import IMCExceptionMemoryOwner.IMCExceptionMemoryOwner.
Import DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.
Local Opaque Store.acc TE.vtyp.

Section Step.
Context {choices k older i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) older i0 s0)
 (wb:edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k.+1) s0 i1 s1)
 (obs:edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k.+2) s1 i2 s2).
Local Notation w := (lane_store wb).
Local Notation r := (lane_store obs).

Variables (initial:LoCircuit.LoCircuit.circuit_state) (whole:seq (seq (VarOrder.T*bits))).
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.
Hypothesis Startup:IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole.
Hypothesis Past:prefix choices initial whole k.+1.
Hypothesis At:reached choices initial whole k.+2 r.

(* In both branches the queue proof consumes Past only through the WB
   cycle. The extended prefix is stored for the next induction step. *)
Theorem normal_step :
 (is_zero (Store.acc 1297%num w)=false \/ ~~is_zero (Store.acc 41924%num w)=false) ->
 (is_zero (Store.acc 8902%num r)=true -> is_zero (Store.acc 9772%num r)=false ->
   is_zero (Store.acc 14810%num r)=true) ->
 context_at choices initial whole k.+2 r /\ prefix choices initial whole k.+2.
Proof.
 move=> WB Quiet.
 have [Same Off]:=IMCExceptionEventHistory.IMCExceptionEventHistory.ordinary ex wb obs WB Quiet.
 split;first exact(conj Legal(conj Startup(conj Past(or_introl Off)))).
 exact(advance _ _ _ _ _ Past At Same).
Qed.

Theorem trap_step opcode :
 Store.acc 8462%num r=[::true] ->
 is_zero (Store.acc 9772%num r)=false ->
 is_zero (Store.acc (key opcode) r)=false -> event_condition opcode r ->
 context_at choices initial whole k.+2 r /\ prefix choices initial whole k.+2.
Proof.
 move=> Event Commit Selected Condition.
 have Raised:=owner_raises obs opcode Commit Selected Condition.
 have Same:=IMCExceptionEventHistory.IMCExceptionEventHistory.active obs Event Commit Raised.
 have Fault:fault_address opcode r.
 { destruct opcode;cbn [event_condition fault_address IMCExceptionFaultRowsAddress.IMCExceptionFaultRowsAddress.address_condition] in Condition |- *;auto. }
 split.
 - split;first exact Legal. split;first exact Startup. split;first exact Past.
   right. exists opcode. exact(conj Selected Fault).
 - exact(advance _ _ _ _ _ Past At Same).
Qed.
End Step.
End IMCExceptionEventTransition.
