From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
Module SingleBitMemoryRead.

Lemma single_bit_cases (word : bits) :
 size word = 1 -> word = [::false] \/ word = [::true].
Proof.
 destruct word as [|bit tail]; first discriminate.
 destruct tail as [|next rest]; last discriminate.
 destruct bit; intro H; [right|left]; reflexivity.
Qed.
(* A depth-two single-reader memory cannot reject a width-correct enable or
   address. This says nothing about whether those widths hold in a run. *)
Theorem depth_two_read_succeeds port memory oldmem oldreads store :
 depth memory = 2 ->
 size (Store.acc (en port) store) = 1 ->
 size (Store.acc (addr port) store) = 1 ->
 exists result, firrtl.LoCircuit.LoCircuit.load_reads [::port] memory oldmem oldreads store = Some result.
Proof.
 intros Depth Enable Address.
 destruct (single_bit_cases _ Enable) as [En|En];
 destruct (single_bit_cases _ Address) as [Addr|Addr];
 cbn [firrtl.LoCircuit.LoCircuit.load_reads]; rewrite En Addr Depth;
 destruct (read_latency memory == 1); simpl; eexists; reflexivity.
Qed.
Print Assumptions depth_two_read_succeeds.
End SingleBitMemoryRead.
