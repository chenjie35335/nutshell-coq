From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require IMCExceptionReferenceTValPayload IMCExceptionTrapPayload.

Module IMCExceptionReferenceTValAgreement.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionReferenceTValPayload.IMCExceptionReferenceTValPayload.
Import IMCExceptionTrapPayload.IMCExceptionTrapPayload.
Local Notation canonical := MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical.
Local Opaque Store.acc TE.vtyp.

(* Characterize both obligations separately, including when the high
   address bits differ. Neither is imposed on the execution domain. *)
Lemma exact_address d r :
 sext 25 (low 39 d)=low 64 r <->
 low 39 d=low 39 r /\ canonical (low 64 r).
Proof.
 have Bound:39<=64 by reflexivity.
 have Low:low 39 (sext 25 (low 39 d))=low 39 d.
 { unfold sext. apply low_size_cat. exact (size_low _ _). }
 split.
 - move=>E. rewrite E (low_low _ Bound) in Low. split; first exact (Logic.eq_sym Low).
   apply (proj1 (sext_roundtrip _)). by rewrite (low_low _ Bound) Low.
 - move=>[Same Canon]. rewrite Same -(low_low r Bound). exact (proj2 (sext_roundtrip _) Canon).
Qed.

Section Actual.
Context {choices p q older i s later j t}
 (dut:edge_view choices p older i s)
 (reference:edge_view choices q later j t).
Local Notation d := (lane_store dut).
Local Notation r := (lane_store reference).

Theorem misaligned_iff (store:bool) :
 is_zero (Store.acc 42807%num d)=true -> is_zero (Store.acc 43598%num d)=false ->
 is_zero (Store.acc 9772%num r)=false -> is_zero (Store.acc 14810%num r)=false ->
 is_zero (Store.acc 14872%num r)=true -> Store.acc 14551%num r=from_nat 8 64 ->
 Store.acc 14917%num r=from_nat 6 (if store then 6 else 4) ->
 let address := Store.acc (if store then 15116%num else 15120%num) r in
 (Store.acc 41991%num d=Store.acc 8981%num r <->
  low 39 (Store.acc 43615%num d)=low 39 address /\ canonical (low 64 address)).
Proof.
 move=>Keep Mis V E M X Code. cbv beta zeta.
 rewrite (misaligned_mtval dut Keep Mis) (machine_mtval reference V E M X) Code.
 destruct store.
 - exact (exact_address (Store.acc 43615%num d) (Store.acc 15116%num r)).
 - exact (exact_address (Store.acc 43615%num d) (Store.acc 15120%num r)).
Qed.

Theorem cleared_agreement :
 is_zero (Store.acc 42680%num d)=false -> is_zero (Store.acc 42784%num d)=true ->
 is_zero (Store.acc 42807%num d)=false ->
 is_zero (Store.acc 9772%num r)=false -> is_zero (Store.acc 14810%num r)=false ->
 is_zero (Store.acc 14872%num r)=true -> Store.acc 14551%num r=from_nat 8 64 ->
 (Store.acc 14917%num r=from_nat 6 2 \/ Store.acc 14917%num r=from_nat 6 3 \/
  Store.acc 14917%num r=from_nat 6 11) ->
 Store.acc 41991%num d=zeros 64 /\ Store.acc 8981%num r=zeros 64.
Proof.
 move=>Trap Machine Clear V E M X Code. split.
 - have Sel:=IMCExceptionTrapUpdate.IMCExceptionTrapUpdate.mtval_arbitration dut.
   cbv beta zeta in Sel. by rewrite Sel Trap Machine Clear.
 - rewrite (machine_mtval reference V E M X). case:Code=>[C|[C|C]]; by rewrite C.
Qed.
End Actual.
Print Assumptions exact_address.
Print Assumptions misaligned_iff.
Print Assumptions cleared_agreement.
End IMCExceptionReferenceTValAgreement.
