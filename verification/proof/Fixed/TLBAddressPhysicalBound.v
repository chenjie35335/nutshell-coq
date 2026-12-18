From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutFixed Require Import SharedCircuitAliases FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot
 TLBAddressQueueMemory TLBAddressQueue TLBAddressReport TLBAddressQueueEdge TLBAddressQueueBounds.
Module TLBAddressPhysicalBound.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Import CheckerRows.CheckerRows TLBAddressQueueMemory.TLBAddressQueueMemory
 TLBAddressQueueEdge.TLBAddressQueueEdge.
Definition full_bit l : VarOrder.T := match l with Level2=>10713%num |Level1=>10784%num |Level0=>10855%num end.
Definition operand l : VarOrder.T := match l with Level2=>10662%num |Level1=>10668%num |Level0=>10673%num end.
Lemma bounded_fit word : bounded word -> bounded (C.fit (Fuint 64) word).
Proof. move=> [Width Upper]. rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ Width). exact (conj Width Upper). Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma queue_value l : Store.acc (operand l) s =
 TLBAddressQueue.AddressQueue.queue_word s (full_bit l) (ram l).
Proof.
 destruct l; [exact (TLBAddressQueue.AddressQueue.dequeue_2 snap)
 |exact (TLBAddressQueue.AddressQueue.dequeue_1 snap)
 |exact (TLBAddressQueue.AddressQueue.dequeue_0 snap)].
Qed.
Theorem from_cells : (forall l, bounded (Store.acc (ram l) s)) ->
 forall l, bounded (Store.acc (operand l) s).
Proof.
 move=> Cells l. rewrite (queue_value l) /TLBAddressQueue.AddressQueue.queue_word.
 case: (TLBAddressQueue.AddressQueue.empty_flag (Store.acc (full_bit l) s)).
 - apply bounded_fit. exact (conj (TLBAddressReport.TLBAddressReport.report_size snap)
   (TLBAddressReport.TLBAddressReport.report_upper_zero snap)).
 - exact (bounded_fit _ (Cells l)).
Qed.
End Runtime.
Theorem generated_bounded choices inputs result :
 generated_lo_run choices inputs = Some result -> 0 < R.input_count inputs ->
 exists state te, S.snapshot choices (R.observation_phase inputs) (C.final_state result) state te /\
 forall l, bounded (Store.acc (operand l) (C.current_values state)).
Proof.
 move=> Run Positive.
 have [state [Root Cells]] := TLBAddressQueueBounds.TLBAddressQueueBounds.generated_reads _ _ _ Run Positive.
 have [actual [te Snap]] := S.observed choices inputs result Run.
 have Equal : actual=state := Some_inj (Logic.eq_trans (Logic.eq_sym (S.root Snap)) Root).
 subst actual. exists state,te. split; first exact Snap.
 exact (from_cells Snap Cells).
Qed.
End TLBAddressPhysicalBound.
Print Assumptions TLBAddressPhysicalBound.generated_bounded.
