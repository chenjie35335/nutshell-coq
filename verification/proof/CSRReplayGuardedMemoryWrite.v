From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require SingleBitMemoryRead CSRReplaySingleMemoryEdge.
Module CSRReplayGuardedMemoryWrite.
Theorem guarded_write_total port mem store oldmem :
 depth mem = 2 -> size (Store.acc (en0 port) store) = 1 ->
 size (Store.acc (mask port) store) = 1 -> size (Store.acc (addr0 port) store) = 1 ->
 (Store.acc (en0 port) store = [::true] -> Store.acc (clk0 port) store = [::true]) ->
 exists next_mem, LoCircuit.LoCircuit.writes [::port] mem store oldmem [::] = Some next_mem.
Proof.
 intros Depth Enable Mask Address Clock.
 destruct (SingleBitMemoryRead.SingleBitMemoryRead.single_bit_cases _ Enable) as [Disabled|Enabled].
 - exists oldmem. cbn [LoCircuit.LoCircuit.writes]. rewrite Disabled. reflexivity.
 - exact (CSRReplaySingleMemoryEdge.CSRReplaySingleMemoryEdge.single_write_total port mem store oldmem Depth Enable Mask Address (Clock Enabled)).
Qed.
Print Assumptions guarded_write_total.
End CSRReplayGuardedMemoryWrite.
