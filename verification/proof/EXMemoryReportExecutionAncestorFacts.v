From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import LoCircuit LoFormalExpr.
From NutProof Require EXMemoryReportExecutionAncestor EXIssueHistoryPrefix.
Module EXMemoryReportExecutionAncestorFacts.
Definition actual_execution q choices initial whole (p:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop :=
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices p)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices p)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices p)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices p)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p)
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices p)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices p)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices p)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices p)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices p)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices p)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices p).
Lemma link_cycle q choices initial whole p next : EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole p next -> EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices next=(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices p).+1.
Proof. move=> Link. destruct Link. reflexivity. Qed.
Lemma link_left_execution q choices initial whole p next : EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole p next ->actual_execution q choices initial whole p.
Proof. move=> Link. destruct Link. assumption. Qed.
Lemma link_right_execution q choices initial whole p next : EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole p next ->actual_execution q choices initial whole next.
Proof.
 move=> Link. destruct Link. unfold actual_execution;cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of].
 eapply EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_next; eassumption.
Qed.
Theorem ancestor_cycle q choices initial whole n p last : EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole n p last ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices last=Nat.add(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices p)n.
Proof.
 move=> Chain. induction Chain as[p|n p middle last Link Chain IH].
 - cbn. lia.
 - have Step:=link_cycle _ _ _ _ _ _ Link. lia.
Qed.
Lemma link_preserves_older_issue q choices initial whole p next id :
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole p next ->Nat.lt id(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices p) ->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices next id=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices p id.
Proof.
 move=> Link. destruct Link. cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of]. move=> Bound.
 exact(EXIssueHistoryPrefix.EXIssueHistoryPrefix.record_old _ _ _ _ Bound).
Qed.
Theorem ancestor_preserves_older_issue q choices initial whole n p last id :
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole n p last ->Nat.lt id(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices p) ->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices last id=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices p id.
Proof.
 move=> Chain. induction Chain as[p|n p middle last Link Chain IH];move=> Bound.
 - reflexivity.
 - have Step:=link_cycle _ _ _ _ _ _ Link.
   have Older:Nat.lt id(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices middle) by lia.
   rewrite (IH Older). exact(link_preserves_older_issue _ _ _ _ _ _ _ Link Bound).
Qed.
Print Assumptions ancestor_cycle.
Print Assumptions link_right_execution.
Print Assumptions ancestor_preserves_older_issue.
End EXMemoryReportExecutionAncestorFacts.
