From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths.
From NutFixed Require Import MemoryPayloadPending MemoryPayloadContext MemoryPayloadOpcode
 MemoryLaneReports RFPortJointReportRows.
Module EventReplayPriorData.
Local Notation bank:=MemoryLaneReports.MemoryLaneReports.bank.
Local Notation pick:=MemoryPayloadOpcode.selected.
Local Notation dec:=RFPortJointReportRows.RFJointReportRows.decode.
Local Opaque MemoryLaneReports.MemoryLaneReports.bank MemoryPayloadOpcode.selected MemoryPayloadContext.translating.
(* The elimination of the idle case is uniform in both predicates.
   The joint consumer instantiates the original alignment and permission functions. *)
Section Any.
Variable aligned:seq Store.t ->bits ->RFPortJointReportRows.RFJointReportRows.row -> bool.
Variable successful:Store.t ->bool ->Store.t ->seq Store.t ->bool.
Definition attempted stores word load:=
 has (fun r=>pick (dec r) word && aligned stores word r) (bank load).
Definition memory word:=has (fun r=>pick (dec r) word) (bank true) ||
 has (fun r=>pick (dec r) word) (bank false).
Definition failed y w x past word:=
 let stores:=w::x::past in
 MemoryPayloadContext.translating w stores &&
 ((attempted stores word true && ~~successful y true w stores) ||
  (attempted stores word false && ~~successful y false w stores)).
Definition data y w x past word:=
 memory word=true -> (MemoryPayloadPending.open_request past <->failed y w x past word=true).
Lemma no_attempt stores word load:
 has (fun r=>pick (dec r) word) (bank load)=false ->attempted stores word load=false.
Proof.
 rewrite /attempted. elim:(bank load)=>[|r tl IH];first reflexivity.
 cbn [has]. move=> /Bool.orb_false_iff [H Tail]. by rewrite H (IH Tail).
Qed.
Lemma not_memory y w x past word:memory word=false -> failed y w x past word=false.
Proof.
 rewrite /memory. move=> /Bool.orb_false_iff [L S0]. rewrite /failed
   (no_attempt (w::x::past) word true L) (no_attempt (w::x::past) word false S0).
 exact (andbF _).
Qed.
Lemma values (a b:bool):(a=b <->(a=true <-> b=true)).
Proof. destruct a,b;intuition discriminate. Qed.
Theorem page y w x past word:
 ((memory word && MemoryPayloadPending.history past=failed y w x past word) <->
  data y w x past word).
Proof.
 rewrite /data. case M:(memory word).
 - rewrite andTb values (MemoryPayloadPending.opened past).
   split;[by move=> H _|by move=> H;apply H].
 rewrite andFb (not_memory _ _ _ _ _ M). split;[by move=> _ Bad|by move=> _].
Qed.
End Any.
Print Assumptions page.
End EventReplayPriorData.
