From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require SingleBitMemoryRead.
Module CSRReplaySingleMemoryEdge.
Theorem single_write_total port mem store oldmem :
 depth mem = 2 -> size (Store.acc (en0 port) store) = 1 ->
 size (Store.acc (mask port) store) = 1 -> size (Store.acc (addr0 port) store) = 1 ->
 Store.acc (clk0 port) store = [::true] ->
 exists next_mem, LoCircuit.LoCircuit.writes [::port] mem store oldmem [::] = Some next_mem.
Proof.
 intros Depth Enable Mask Address Clock.
 destruct (SingleBitMemoryRead.SingleBitMemoryRead.single_bit_cases _ Enable) as [En|En];
 destruct (SingleBitMemoryRead.SingleBitMemoryRead.single_bit_cases _ Mask) as [MaskValue|MaskValue];
 destruct (SingleBitMemoryRead.SingleBitMemoryRead.single_bit_cases _ Address) as [Addr|Addr];
 cbn [LoCircuit.LoCircuit.writes]; rewrite En MaskValue Addr Clock Depth;
 simpl; eexists; reflexivity.
Qed.
Theorem single_sample_total port mem store oldmem oldreads :
 depth mem = 2 -> size (Store.acc (en port) store) = 1 ->
 size (Store.acc (addr port) store) = 1 -> Store.acc (clk port) store = [::true] ->
 exists next_reads, LoCircuit.LoCircuit.sample_reads [::port] mem store oldmem oldreads = Some next_reads.
Proof.
 intros Depth Enable Address Clock.
 destruct (SingleBitMemoryRead.SingleBitMemoryRead.single_bit_cases _ Enable) as [En|En];
 destruct (SingleBitMemoryRead.SingleBitMemoryRead.single_bit_cases _ Address) as [Addr|Addr];
 cbn [LoCircuit.LoCircuit.sample_reads]; rewrite En Addr Clock Depth;
 simpl; eexists; reflexivity.
Qed.
Print Assumptions single_write_total.
Print Assumptions single_sample_total.
End CSRReplaySingleMemoryEdge.
