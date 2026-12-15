From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMCExceptionSupervisorTval IMCExceptionTvalHold IMCExceptionTvalObservation
 IMCExceptionReferenceTValHold IMCExceptionReferenceTValAgreement IMCExceptionTvalClear.
Module IMCExceptionTvalStep.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionTrapRetiming.IMCExceptionTrapRetiming.
Import IMCExceptionReferenceTVal.IMCExceptionReferenceTVal.
Import IMCExceptionReferenceTValAgreement.IMCExceptionReferenceTValAgreement.
Import IMCExceptionTvalObservation.IMCExceptionTvalObservation.
Local Notation canonical := MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical.
Local Opaque Store.acc TE.vtyp.

Section Actual.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices p0 older i0 s0)
 (wb:edge_view choices p1 s0 i1 s1)
 (obs:edge_view choices p2 s1 i2 s2).
Local Notation d := (lane_store ex).
Local Notation r := (lane_store obs).
Local Notation dn := (LoCircuit.LoCircuit.next_registers (view_state ex)).
Local Notation rn := (LoCircuit.LoCircuit.next_registers (view_state obs)).

Hypothesis Previous:tval_pair wb.
Hypothesis Reset:is_zero (Store.acc 41544%num d)=true.
Hypothesis Nonwrite:is_zero (Store.acc 43804%num d)=true.
Hypothesis NoPF:is_zero (Store.acc 43618%num d)=true.
Hypothesis Nondeleg:is_zero (Store.acc 42784%num d)=true.
Hypothesis RefReset:is_zero (Store.acc 8902%num r)=true.

Theorem regular :
 is_zero (Store.acc 42680%num d)=true ->
 is_zero (Store.acc 43598%num d)=true ->
 ordinary r -> tval_pair obs.
Proof.
 move=>NoTrap NoMis Quiet k.
 have [RS RM]:=IMCExceptionReferenceTValHold.IMCExceptionReferenceTValHold.next_hold obs RefReset Quiet.
 apply (paired_hold ex wb obs (Tval k) (Previous k)).
 - destruct k.
   + exact(IMCExceptionSupervisorTval.IMCExceptionSupervisorTval.preserve ex Reset Nonwrite NoPF Nondeleg).
   + exact(IMCExceptionTvalHold.IMCExceptionTvalHold.machine_tval_hold ex Reset NoTrap Nonwrite NoPF NoMis).
 - destruct k;[exact RS|exact RM].
Qed.

(* Separate the stored relation from the instruction-specific address
   proof. The supervisor value is retained even when the machine value
   changes. *)
Definition payload_condition : Prop :=
 (is_zero (Store.acc 43598%num d)=true /\
  (Store.acc 14917%num r=from_nat 6 2 \/ Store.acc 14917%num r=from_nat 6 3 \/
   Store.acc 14917%num r=from_nat 6 11)) \/
 (exists store:bool,
  is_zero (Store.acc 43598%num d)=false /\
  Store.acc 14917%num r=from_nat 6 (if store then 6 else 4) /\
  let address:=Store.acc (if store then 15116%num else 15120%num) r in
  low 39 (Store.acc 43615%num d)=low 39 address /\ canonical (low 64 address)).

Theorem machine :
 Store.acc 42657%num d=[::false] ->
 is_zero (Store.acc 42680%num d)=false ->
 is_zero (Store.acc 9772%num r)=false -> is_zero (Store.acc 14810%num r)=false ->
 is_zero (Store.acc 14872%num r)=true -> Store.acc 14551%num r=from_nat 8 64 ->
 no_csr_instruction r -> payload_condition -> tval_pair obs.
Proof.
 move=>IRQ Trap Valid Event Machine XLEN NoCSR Payload k. destruct k.
 - have DS:=IMCExceptionSupervisorTval.IMCExceptionSupervisorTval.preserve ex Reset Nonwrite NoPF Nondeleg.
   have RS:=proj1 (IMCExceptionReferenceTValPayload.IMCExceptionReferenceTValPayload.machine_next
      obs RefReset Valid Event Machine XLEN NoCSR).
   exact(paired_hold ex wb obs (Tval DUTTValCSRBindings.DUTTValCSRBindings.STVal)
      (Previous DUTTValCSRBindings.DUTTValCSRBindings.STVal) DS RS).
 - apply (matched_update ex wb obs (Tval DUTTValCSRBindings.DUTTValCSRBindings.MTVal)).
   change (Store.acc 41881%num dn=Store.acc 9665%num rn).
   have DUT:Store.acc 41881%num dn=Store.acc 41991%num d.
   { have Update:=IMCExceptionTrapUpdate.IMCExceptionTrapUpdate.mtval_arbitration ex.
     cbv beta zeta in Update.
     rewrite (IMCExceptionTrapNext.IMCExceptionTrapNext.machine_tval_register ex Reset Trap Nondeleg)
       Update Trap Nondeleg. by case:(is_zero (Store.acc 42807%num d)). }
   have REF:=proj2 (IMCExceptionReferenceTVal.IMCExceptionReferenceTValNext.reset_clear obs RefReset).
   rewrite DUT REF.
   have Clear:=IMCExceptionTvalClear.IMCExceptionTvalClear.synchronous_clear ex IRQ NoPF.
   destruct Payload as [[NoMis Code]|[store [Mis [Code Address]]]].
   + rewrite NoMis in Clear.
     have [D R]:=cleared_agreement ex obs Trap Nondeleg Clear Valid Event Machine XLEN Code.
     by rewrite D R.
   + rewrite Mis in Clear.
     exact((proj2 (misaligned_iff ex obs store Clear Mis Valid Event Machine XLEN Code)) Address).
Qed.
End Actual.
Print Assumptions regular.
Print Assumptions machine.
End IMCExceptionTvalStep.
