From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceMemoryAlignmentExact.
From NutProof Require IMCExceptionReferenceOrigin IMCExceptionSystemEvent IMCExceptionFaultRowsAddress.
Module IMCExceptionReferenceOriginRows.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionFaultRowsAddress.IMCExceptionFaultRowsAddress.
Import IMCExceptionSystemEvent.IMCExceptionSystemEvent.
Import IMCExceptionReferenceOrigin.IMCExceptionReferenceOrigin.
Import ReferenceMemoryAlignmentExact.ReferenceMemoryAlignmentExact.

(* Store alignment is relevant to raising an event even though the
   store has no destination register. ECALL uses the positive-cycle
   reference machine-mode invariant. *)
Definition event_condition i (s:Store.t) : Prop :=
 match i with
 | ECALL => Store.acc 9626%num s=[::true;true]
 | SH => is_zero (extract 0 0 (Store.acc 36890%num s))=false
 | SW => is_zero (extract 1 0 (Store.acc 37081%num s))=false
 | SD => is_zero (extract 2 0 (Store.acc 37272%num s))=false
 | _ => address_condition i s
 end.

Lemma bank_condition i s : event_condition i s -> address_condition i s.
Proof. destruct i;cbn [event_condition address_condition];auto. Qed.


Definition flags i (s:Store.t) :=
 match i with
 | ECALL => enabled s 30282%num || enabled s 30284%num || enabled s 30285%num
 | EBREAK => true
 | LH => is_zero (Store.acc 32143%num s)
 | LW => is_zero (Store.acc 31784%num s)
 | LHU => is_zero (Store.acc 31123%num s)
 | LWU => is_zero (Store.acc 28806%num s)
 | LD => is_zero (Store.acc 28449%num s)
 | SH => is_zero (Store.acc 30587%num s)
 | SW => is_zero (Store.acc 30338%num s)
 | SD => is_zero (Store.acc 28138%num s)
 end.
Definition trigger s i := enabled s (key i) && flags i s.
Definition instructions := [::LH; LW; LHU; SH; SW; EBREAK; ECALL; LWU; LD; SD].
Lemma all_instructions i : List.In i instructions.
Proof. destruct i; cbn[instructions List.In]; tauto. Qed.
Lemma merge (p q a b c d:bool) :
 p = (a || b) -> q = (c || d) -> (p || q) = ((a || c) || (b || d)).
Proof. move=>-> ->. by destruct a,b,c,d. Qed.
Lemma alignment_split (a b c:bool) :
 (a && (~~ (~~ b) || c)) = ((a && b) || (a && c)).
Proof. by destruct a,b,c. Qed.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation signal := (enabled s).
Local Notation hit := (trigger s).

(* All nonalignment memory conditions remain visible. Each byte operation
   stays on the residual side with the circuit's original checks. *)
Definition other_before :=
  (signal 32400%num && (~~ signal 32486%num || (signal 32547%num && ~~ signal 32563%num))) ||
  (signal 32041%num && (signal 32204%num && ~~ signal 32220%num)) ||
  (signal 31682%num && (signal 31845%num && ~~ signal 31861%num)) ||
  (signal 31377%num && (signal 31677%num || (signal 31485%num && ~~ signal 31501%num))) ||
  (signal 31021%num && (signal 31181%num && ~~ signal 31197%num)) ||
  (signal 30795%num && (signal 31016%num || (signal 30831%num && ~~ signal 30847%num))) ||
  (signal 30547%num && (signal 30607%num && ~~ signal 30623%num)) ||
  (signal 30298%num && (signal 30358%num && ~~ signal 30374%num)).
Definition covered_before := (false || hit LH || hit LW || false || hit LHU || false || hit SH || hit SW).
Lemma split_before : memory_before_system view = (covered_before || other_before).
Proof.
 unfold memory_before_system, covered_before, other_before.
apply merge; [ apply merge; [ apply merge; [ apply merge; [ apply merge; [ apply merge; [ apply merge; [
   reflexivity |
   exact (alignment_split (signal 32041%num) (is_zero (Store.acc 32143%num s)) (signal 32204%num && ~~ signal 32220%num))] |
   exact (alignment_split (signal 31682%num) (is_zero (Store.acc 31784%num s)) (signal 31845%num && ~~ signal 31861%num))] |
   reflexivity] |
   exact (alignment_split (signal 31021%num) (is_zero (Store.acc 31123%num s)) (signal 31181%num && ~~ signal 31197%num))] |
   reflexivity] |
   exact (alignment_split (signal 30547%num) (is_zero (Store.acc 30587%num s)) (signal 30607%num && ~~ signal 30623%num))] |
   exact (alignment_split (signal 30298%num) (is_zero (Store.acc 30338%num s)) (signal 30358%num && ~~ signal 30374%num))].
Qed.
Definition other_after :=
  (signal 28704%num && (signal 28864%num && ~~ signal 28880%num)) ||
  (signal 28347%num && (signal 28508%num && ~~ signal 28524%num)) ||
  (signal 28098%num && (signal 28158%num && ~~ signal 28174%num)).
Definition covered_after := (hit LWU || hit LD || hit SD).
Lemma split_after : memory_after_system view = (covered_after || other_after).
Proof.
 unfold memory_after_system, covered_after, other_after.
apply merge; [ apply merge; [
   exact (alignment_split (signal 28704%num) (is_zero (Store.acc 28806%num s)) (signal 28864%num && ~~ signal 28880%num)) |
   exact (alignment_split (signal 28347%num) (is_zero (Store.acc 28449%num s)) (signal 28508%num && ~~ signal 28524%num))] |
   exact (alignment_split (signal 28098%num) (is_zero (Store.acc 28138%num s)) (signal 28158%num && ~~ signal 28174%num))].
Qed.

Definition residual := initial_event view || jump_or_branch view ||
 other_before || false || other_after || compressed_memory view ||
 return_event view || csr_event view || default_event view.
Definition covered := false || false || covered_before || (hit EBREAK || hit ECALL) ||
 covered_after || false || false || false || false.
Lemma exact_split : sources view = (covered || residual).
Proof.
 unfold sources,covered,residual.
 apply merge; last by reflexivity.
 apply merge; last by reflexivity.
 apply merge; last by reflexivity.
 apply merge; last by reflexivity.
 apply merge; last exact split_after.
 apply merge.
 - apply merge; last exact split_before. by reflexivity.
 - unfold system_event. rewrite orbF.
   change ((signal 30289%num || hit ECALL)=((signal 30289%num && true) || hit ECALL)).
   by rewrite andbT.
Qed.
Lemma covered_list : covered = List.existsb hit instructions.
Proof.
 unfold covered,covered_before,covered_after. cbn[instructions List.existsb].
 by rewrite ?orbF ?orFb !orbA.
Qed.
Lemma exact_alignment i :
 i<>ECALL -> (flags i s=true <-> event_condition i s).
Proof.
 destruct i; cbn [flags event_condition address_condition]; move=>Different.
 - by exfalso; apply Different.
 - by split.
 - rewrite (exact_32143 view). symmetry. apply inactive_bit.
 - rewrite (exact_31784 view). symmetry. apply inactive_bit.
 - rewrite (exact_31123 view). symmetry. apply inactive_bit.
 - rewrite (exact_28806 view). symmetry. apply inactive_bit.
 - rewrite (exact_28449 view). symmetry. apply inactive_bit.
 - rewrite (exact_30587 view). symmetry. apply inactive_bit.
 - rewrite (exact_30338 view). symmetry. apply inactive_bit.
 - rewrite (exact_28138 view). symmetry. apply inactive_bit.
Qed.

Lemma call_or_other i : i=ECALL \/ i<>ECALL.
Proof. destruct i; first by left. all: right; discriminate. Qed.
Lemma flags_sufficient i :
 Store.acc 9626%num s=[::true;true] -> flags i s=true -> event_condition i s.
Proof.
 move=>Machine H.
 case:(call_or_other i)=>D.
 - subst i. exact Machine.
 - exact (proj1 (exact_alignment i D) H).
Qed.
Lemma enabled_true id : signal id=true <-> is_zero (Store.acc id s)=false.
Proof. unfold enabled. by case:(is_zero _); split; move=>H; try discriminate H. Qed.

(* The reverse direction produces a concrete class and the matching
   failed address check unless a separately named residual path fired. *)
Theorem event_witness :
 Store.acc 9626%num s=[::true;true] ->
 is_zero (Store.acc 14810%num s)=false ->
 is_zero (Store.acc 9772%num s)=false /\
 ((exists i, is_zero (Store.acc (key i) s)=false /\ event_condition i s) \/ residual=true).
Proof.
 move=>Machine Raised. have [V H]:=proj1 (valid_and_origin view) Raised.
 split; first exact V.
 rewrite exact_split covered_list in H. move/orP:H=>[F|F]; last by right.
 left. apply List.existsb_exists in F. destruct F as [i [_ Fire]].
 exists i. unfold trigger in Fire. move/andP:Fire=>[K Cond].
 exact (conj (proj1 (enabled_true _) K) (flags_sufficient i Machine Cond)).
Qed.
Theorem owner_raises i :
 is_zero (Store.acc 9772%num s)=false ->
 is_zero (Store.acc (key i) s)=false ->
 event_condition i s ->
 Store.acc 14810%num s=[::true].
Proof.
 move=>Valid Active Condition.
 have Trigger: flags i s=true \/ i=ECALL.
 { case:(call_or_other i)=>D; first by right.
   left. exact (proj2 (exact_alignment i D) Condition). }
 destruct Trigger as [Trigger|Call].
 - apply (active_word view). apply (proj2 (valid_and_origin view)). split; first exact Valid.
   rewrite exact_split covered_list. apply/orP; left.
   apply List.existsb_exists. exists i. split; first exact (all_instructions i).
   by rewrite /trigger (proj2 (enabled_true _) Active) Trigger.
 - subst i. exact (ecall_raises view Valid Active Condition).
Qed.
Theorem event_iff :
 Store.acc 9626%num s=[::true;true] ->
 (is_zero (Store.acc 14810%num s)=false <->
 is_zero (Store.acc 9772%num s)=false /\
 ((exists i, is_zero (Store.acc (key i) s)=false /\ event_condition i s) \/ residual=true)).
Proof.
 move=>Machine. split; first exact (event_witness Machine).
 move=>[Valid [[i [K Cond]]|F]].
 - by rewrite (owner_raises i Valid K Cond).
 - apply (proj2 (valid_and_origin view)). split; first exact Valid.
   by rewrite exact_split F orbT.
Qed.
End Actual.
Print Assumptions exact_split.
Print Assumptions owner_raises.
Print Assumptions event_witness.
Print Assumptions event_iff.
End IMCExceptionReferenceOriginRows.
