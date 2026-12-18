From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutFixed Require Import RFPortCSRDUT RFPortCSRBinding FixedCSRPresence.
Module RFJointCatalog.
Definition dut := map CSRDUT.code CSRBinding.entries.
Definition spec := FixedCSRPresence.FixedCSRPresence.keys.
Definition counters := [::from_nat 12 2816;from_nat 12 2818].
Definition checked := filter (fun a=> (a \in dut) && (a \notin counters)) spec.
Definition extra := filter (fun a=>a \notin dut) spec.
Definition private := filter (fun a=>a \notin spec) dut.
Lemma geometry :
 [&& uniq dut,uniq spec,size dut==37,size spec==175,size checked==34,
     size extra==139,private==[::from_nat 12 2817] &
     all (fun a=> (a \in dut) && (a \in spec)) counters].
Proof. vm_compute;reflexivity. Qed.
Local Opaque dut spec.
Lemma split_table (hardware reference counts:seq bits) a:List.In a reference ->
 (a \in filter (fun b=> (b \in hardware) && (b \notin counts)) reference) \/
 (a \in counts) \/ (a \in filter (fun b=>b \notin hardware) reference).
Proof.
 move=> H.
 have Live:(a \in reference).
 {
   move:H. generalize reference. elim=>[|k ks IH] //=.
   move=> [E|I];rewrite inE;[by rewrite E eqxx|by rewrite (IH I) orbT]. }
 rewrite mem_filter mem_filter Live.
 case Hit:(a \in hardware).
 - case C:(a \in counts);[right;left|left];reflexivity.
 - right;right. reflexivity.
Qed.
Lemma partition a:List.In a spec ->
 (a \in checked) \/ (a \in counters) \/ (a \in extra).
Proof. exact (split_table dut spec counters a). Qed.
Print Assumptions geometry.
Print Assumptions partition.
End RFJointCatalog.
