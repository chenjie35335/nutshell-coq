From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMCExceptionZeroTvalRef IMCExceptionReferenceTValAgreement.

Module IMCExceptionX0Update.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionTrapRetiming.IMCExceptionTrapRetiming.
Import IMCExceptionZeroTvalRef.IMCExceptionZeroTvalRef.
Local Opaque Store.acc TE.vtyp.

(* A machine MTVAL write overwrites the old value. STVAL does not enter
   the claim, so this step does not require any earlier CSR comparison. *)
Section Actual.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices p0 older i0 s0)
 (wb:edge_view choices p1 s0 i1 s1)
 (obs:edge_view choices p2 s1 i2 s2).
Local Notation d := (lane_store ex).
Local Notation r := (lane_store obs).
Local Notation dn := (LoCircuit.LoCircuit.next_registers (view_state ex)).
Local Notation rn := (LoCircuit.LoCircuit.next_registers (view_state obs)).

Theorem write (store:bool) :
 is_zero (Store.acc 41544%num d)=true ->
 is_zero (Store.acc 42784%num d)=true ->
 Store.acc 42657%num d=[::false] ->
 is_zero (Store.acc 42680%num d)=false ->
 is_zero (Store.acc 43618%num d)=true ->
 is_zero (Store.acc 43598%num d)=false ->
 is_zero (Store.acc 8902%num r)=true ->
 is_zero (Store.acc 9772%num r)=false ->
 is_zero (Store.acc 14810%num r)=false ->
 is_zero (Store.acc 14872%num r)=true ->
 Store.acc 14551%num r=from_nat 8 64 ->
 Store.acc 14917%num r=from_nat 6 (if store then 6 else 4) ->
 let address:=Store.acc (if store then 15116%num else 15120%num) r in
 low 39 (Store.acc 43615%num d)=low 39 address /\
 MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical (low 64 address) ->
 paired_mtval obs.
Proof.
 move=>Reset Nondeleg IRQ Trap NoPF Mis RefReset Valid Event Machine XLEN Code address Fields.
 apply (matched_update ex wb obs tag).
 change (Store.acc 41881%num dn=Store.acc 9665%num rn).
 have Clear:=IMCExceptionTvalClear.IMCExceptionTvalClear.synchronous_clear ex IRQ NoPF.
 rewrite Mis in Clear.
 have Agree:=proj2 (IMCExceptionReferenceTValAgreement.IMCExceptionReferenceTValAgreement.misaligned_iff
    ex obs store Clear Mis Valid Event Machine XLEN Code) Fields.
 rewrite (proj2 (IMCExceptionReferenceTVal.IMCExceptionReferenceTValNext.reset_clear obs RefReset)) -Agree
    (IMCExceptionTrapNext.IMCExceptionTrapNext.machine_tval_register ex Reset Trap Nondeleg).
 have Update:=IMCExceptionTrapUpdate.IMCExceptionTrapUpdate.mtval_arbitration ex.
 cbv beta zeta in Update. by rewrite Update Trap Nondeleg Clear.
Qed.
End Actual.
End IMCExceptionX0Update.
