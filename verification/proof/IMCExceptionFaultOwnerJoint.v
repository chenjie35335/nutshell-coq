From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IMCExceptionFaultOwnerValid IMCExceptionFaultOwnerPayload IMCExceptionFaultOwnerCommit.
Module IMCExceptionFaultOwnerJoint.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.
Import IMCExceptionFaultOwnerPayload.IMCExceptionFaultOwnerPayload.
Import IMCExceptionFaultOwnerCommit.IMCExceptionFaultOwnerCommit.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids
 LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices p0 older i0 s0)
 (wb:edge_view choices p1 s0 i1 s1)
 (obs:edge_view choices p2 s1 i2 s2).
Local Notation e := (lane_store ex).
Local Notation w := (lane_store wb).
Local Notation o := (lane_store obs).

(* A valid event alone permits an interrupt and makes no claim of commit. *)
Theorem observed_event :
 Store.acc 8462%num o = [::true] ->
 is_zero (Store.acc 1297%num e) = true /\
 is_zero (Store.acc 1297%num w) = true /\
 is_zero (Store.acc 41496%num e) = false /\
 (is_zero (Store.acc 42038%num e) = false \/ is_zero (Store.acc 42657%num e) = false).
Proof.
 have [_ [_ [Trap _]]] := control ex.
 rewrite (event_valid ex wb obs) Trap.
 move=> H. injection H as Enabled.
 move/andP: Enabled=> [/andP [R0 R1] Active].
 split; first exact R0. split; first exact R1.
 case: (is_zero (Store.acc 42038%num e)) Active;
 case: (is_zero (Store.acc 42657%num e));
 case: (is_zero (Store.acc 41496%num e)); simpl; intuition discriminate.
Qed.

(* Distinguish a synchronous observation by the actual interrupt bit.
   Neither a fault code nor a capture, flush or reset fact is assumed. *)
Theorem committed_sync :
 Store.acc 9772%num o = [::true] ->
 Store.acc 8462%num o = [::true] ->
 is_zero (Store.acc 42657%num e) = true ->
 is_zero (Store.acc 1297%num e) = true /\
 is_zero (Store.acc 1297%num w) = true /\
 is_zero (Store.acc 7951%num e) = true /\
 is_zero (Store.acc 8256%num e) = false /\
 is_zero (Store.acc 41496%num e) = false /\
 is_zero (Store.acc 42038%num e) = false /\
 Store.acc 7921%num w = [::true] /\
 Store.acc 7920%num w = low 64 (Store.acc 7678%num e) /\
 Store.acc 8454%num o = Store.acc 7920%num w /\
 Store.acc 9773%num o = low 32 (Store.acc 8454%num o) /\
 Store.acc 8456%num o = low 64 (Store.acc 42794%num e) /\
 Store.acc 8458%num o = zext 60 (low 4 (Store.acc 42652%num e)).
Proof.
 move=> Commit Event NoIRQ.
 have [R0 [R1 [Live Source]]] := observed_event Event.
 have Fault : is_zero (Store.acc 42038%num e) = false.
 { case: Source=> [F|I]; first exact F. by rewrite NoIRQ in I. }
 have [Capture [WB [Word [Instruction Input]]]] := committed_instruction ex wb obs Commit.
 have [_ [Cause [PC _]]] := synchronous_event ex wb obs Live Fault.
 have Flush : is_zero (Store.acc 7951%num e) = true.
 { rewrite (flush_alias ex).
   rewrite (commit_slot ex wb obs) R1 R0 Capture in Commit.
   by case: (is_zero (Store.acc 8320%num e)) Commit. }
 exact (conj R0 (conj R1 (conj Flush (conj Capture (conj Live (conj Fault (conj WB
   (conj Word (conj Instruction (conj Input (conj PC Cause))))))))))).
Qed.
End Actual.
End IMCExceptionFaultOwnerJoint.
