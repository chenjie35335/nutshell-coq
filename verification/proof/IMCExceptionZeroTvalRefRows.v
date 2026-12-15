From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require IMCExceptionTerminalEvents IMCExceptionReferenceOriginScope
 IMCExceptionReferenceFaultKey IMCExceptionReferenceSystemTval IMCExceptionSystemEvent.

Module IMCExceptionZeroTvalRefRows.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionTerminalEvents.IMCExceptionTerminalEvents.
Import IMCExceptionReferenceFaultKey.IMCExceptionReferenceFaultKey.
Import IMCExceptionSystemEvent.IMCExceptionSystemEvent.
Import IMCExceptionReferenceSystemTval.IMCExceptionReferenceSystemTval.
Local Opaque Store.acc TE.vtyp.

Section Actual.
Context {choices phase previous inputs states}
 (obs:edge_view choices phase previous inputs states).
Local Notation r := (lane_store obs).
Local Notation raw := (Store.acc 9773%num r).

(* The compressed class and ordinary EBREAK choose different reference
   causes. Both causes select the zero arm of the MTVAL payload. *)
Theorem row_event (d:Store.t) :
 Store.acc 9626%num r=[::true;true] ->
 is_zero (Store.acc 9772%num r)=false ->
 (compressed_row d r \/ (source_pattern ECALL raw \/ source_pattern EBREAK raw)) ->
 Store.acc 14810%num r=[::true] /\
 (Store.acc 14917%num r=from_nat 6 2 \/ Store.acc 14917%num r=from_nat 6 3 \/
  Store.acc 14917%num r=from_nat 6 11).
Proof.
 move=>Machine Valid [Short|[Call|Break]].
 - have Omitted:=proj1 (terminal_split d r Short).
   have [Event Code]:=IMCExceptionReferenceOriginScope.IMCExceptionReferenceOriginScope.omitted_event
     obs Machine Valid Omitted.
   exact (conj Event (or_introl Code)).
 - have K:=IMCExceptionReferenceFaultKey.IMCExceptionReferenceFaultKey.active
     obs ECALL Machine Valid Call.
   split; first exact (ecall_raises obs Valid K Machine).
   right; right. exact (ecall_cause obs Machine Valid K).
 - have K:=IMCExceptionReferenceFaultKey.IMCExceptionReferenceFaultKey.active
     obs EBREAK Machine Valid Break.
   split; first exact (ebreak_raises obs Valid K).
   right; left. exact (ebreak_cause obs Valid K).
Qed.
End Actual.
End IMCExceptionZeroTvalRefRows.
