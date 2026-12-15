From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExpectedCursorLedger EXMemoryReportExecutionAncestor LoadSynchronizedReceiptExecution ActualRegisterLane.

Module IMCExceptionCursorLedger.
Import IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Definition wires {choices} (p:point choices) :=
 ActualRegisterLane.ActualRegisterLane.lane_store (actual choices p).

(* First event delay is in WB. The second delay belongs to the checker.
   Preserve the existing raw code, owner, cycle, pc and saved target. *)
Definition wb_event {choices} (p:point choices) := ~~ is_zero (Store.acc 41924%num (wires p)).
Definition trap_receipt (r:receipt) : receipt :=
 Retired (retired_owner r) (retired_cycle r) (retired_code r) (retired_pc r)
   (retired_saved_target r) (low 39 (retired_saved_target r)).
Definition receipt_at choices (p:point choices) owner :=
 if wb_event p then option_map trap_receipt (actual_receipt choices p owner)
 else actual_receipt choices p owner.

Definition step choices (before after:point choices) expected last :=
 if is_zero (Store.acc 1297%num (wires after)) then
 match retire_owner choices before with
 | Some owner => match receipt_at choices before owner with
   | Some r => (retired_successor r, Some r)
   | None => (expected,last)
   end
 | None => (expected,last)
 end else (reset_pc,None).

Lemma ordinary_step choices (before after:point choices) expected last :
 wb_event before=false ->
 step choices before after expected last=advance choices before after expected last.
Proof. move=>NoEvent. by rewrite /step /receipt_at NoEvent /wires. Qed.

Lemma reset_or_bubble choices (before after:point choices) expected last :
 (is_zero (Store.acc 1297%num (wires after))=false \/ retire_owner choices before=None) ->
 step choices before after expected last=advance choices before after expected last.
Proof.
 move=>[Hot|Bubble];rewrite /step /advance;[by rewrite Hot /wires|by rewrite Bubble /wires].
Qed.

Theorem trap_step choices (before after:point choices) expected last owner r :
 is_zero (Store.acc 1297%num (wires after))=true ->
 wb_event before=true -> retire_owner choices before=Some owner ->
 actual_receipt choices before owner=Some r ->
 step choices before after expected last=
   (low 39 (Store.acc 46586%num (wires before)),Some (trap_receipt r)) /\
 retired_owner (trap_receipt r)=owner /\ retired_cycle (trap_receipt r)=cycle choices before /\
 retired_pc (trap_receipt r)=Store.acc 7919%num (wires before) /\
 retired_successor (trap_receipt r)=low 39 (Store.acc 46586%num (wires before)).
Proof.
 move=>Reset Event Retire Receipt.
 have [issue [Source [Owner [Cycle [Code [PC Target]]]]]]:=receipt_from_owner choices before owner r Receipt.
 rewrite /step Reset Retire /receipt_at Event Receipt.
 change ((low 39 (retired_saved_target r),Some (trap_receipt r))=
   (low 39 (Store.acc 46586%num (wires before)),Some (trap_receipt r)) /\
   retired_owner r=owner /\ retired_cycle r=cycle choices before /\
   retired_pc r=Store.acc 7919%num (wires before) /\
   low 39 (retired_saved_target r)=low 39 (Store.acc 46586%num (wires before))).
 rewrite Target. exact(conj Logic.eq_refl (conj Owner (conj Cycle (conj PC Logic.eq_refl)))).
Qed.

(* As in the old cursor, a hardware receipt never reads the reference PC.
   Its agreement with reference next PC is proved independently. *)
Theorem trap_step_reference choices (before after:point choices) expected last owner r :
 is_zero (Store.acc 1297%num (wires after))=true ->
 wb_event before=true -> retire_owner choices before=Some owner ->
 actual_receipt choices before owner=Some r ->
 low 39 (Store.acc 46586%num (wires before))=zeros 39 ->
 low 39 (Store.acc 9699%num (LoCircuit.LoCircuit.next_registers
    (ActualFlatEdgeView.ActualFlatEdgeView.view_state (actual choices after))))=zeros 39 ->
 reference_match choices after (step choices before after expected last).1.
Proof.
 move=>Reset Event Retire Receipt Target RefPC.
 rewrite (proj1 (trap_step choices before after expected last owner r Reset Event Retire Receipt)) Target /reference_match RefPC.
 reflexivity.
Qed.

(* A replay starts at the same physical reset seed as IMCPCExpectedCursorLedger.
   Later nonfault steps can reuse advance even after a fault, with the new
   expected and last as parameters. *)
Inductive history choices initial whole : point choices -> bits -> option receipt -> Prop :=
| seed : forall current records,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 cycle choices current=0 ->
 history choices initial whole current (initial_shadow (wires current)).1 (initial_shadow (wires current)).2
| more : forall before after expected last records,
 history choices initial whole before expected last ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle (cycle choices after))
   1 [::lo_module_0] 0%num [::] (states choices before) (inputs choices after) false=Some (states choices after) ->
 history choices initial whole after (step choices before after expected last).1 (step choices before after expected last).2.

Theorem prefix choices initial whole current records :
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists expected last,history choices initial whole current expected last.
Proof.
 move=>Run. induction Run as [reset_inputs i st view Init Eval InitialPrefix Trace|before after records Past IH Link Eval].
 - eexists;eexists. apply(seed choices initial whole _ [::]);last reflexivity.
   exact(LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first choices initial whole reset_inputs i st view Init Eval InitialPrefix Trace).
 - have [expected [last History]]:=IH. eexists;eexists.
   exact(more choices initial whole before after expected last records History Past Link Eval).
Qed.
Print Assumptions trap_step.
Print Assumptions trap_step_reference.
Print Assumptions prefix.
End IMCExceptionCursorLedger.
