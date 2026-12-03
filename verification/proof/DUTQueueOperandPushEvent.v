From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import TypeFlowCertificates DUTAddControlView DUTQueueOperandPushFlow.
Definition queue_operand_push_event_fields := [::(314%num,(Fuint 2,from_nat 2 0));(1332%num,(Fuint 1,from_nat 1 1));(1330%num,(Fuint 1,from_nat 1 1));(2221%num,(Fuint 1,from_nat 1 0));(2223%num,(Fuint 1,from_nat 1 1));(3344%num,(Fuint 5,from_nat 5 3));(3345%num,(Fuint 5,from_nat 5 2));(3348%num,(Fuint 1,from_nat 1 0));(3349%num,(Fuint 1,from_nat 1 0))].
Definition queue_operand_push_event store := forall identifier typ word,
 List.In (identifier,(typ,word)) queue_operand_push_event_fields -> Store.acc identifier store=word.
Definition queue_operand_actual_frontier store := queue_operand_slot0_push_frontier (Store.acc (842%num) store) (Store.acc (845%num) store) (Store.acc (854%num) store) (Store.acc (857%num) store) (Store.acc (2911%num) store) (Store.acc (2913%num) store) (Store.acc (2919%num) store) (Store.acc (2921%num) store).
Lemma queue_operand_actual_frontier_coverage store :
 all (fun field=>(field \in queue_operand_push_event_fields) || (Store.acc field.1 store==field.2.2))
 (queue_operand_actual_frontier store)=true.
Proof.
 cbn[queue_operand_actual_frontier queue_operand_slot0_push_frontier queue_operand_push_event_fields all].
 rewrite !eqxx. reflexivity.
Qed.
Theorem queue_operand_actual_frontier_values store : queue_operand_push_event store ->
 forall identifier typ word, List.In (identifier,(typ,word)) (queue_operand_actual_frontier store) ->
 Store.acc identifier store=word.
Proof.
 move=> Event identifier typ word Member.
 have Covered:=TFN.all_list_member _ _ _ _ (queue_operand_actual_frontier_coverage store) Member.
 move/orP:Covered=>[Chosen|/eqP Equal].
 - exact(Event _ _ _ (control_mem_list _ _ _ Chosen)).
 - exact Equal.
Qed.
Print Assumptions queue_operand_actual_frontier_values.
