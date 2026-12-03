From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
Module RC := LoCircuit.LoCircuit.
Module RR := LoFormalCircuit.LoFormalCircuit.
Module RF := LoFormalExpr.LoFormalExpr.

Lemma register_drives_append choices phase path prefix suffix regs known store types :
 forall initial,
 RR.register_drives choices phase path (prefix ++ suffix) regs known store types initial =
 match RR.register_drives choices phase path prefix regs known store types initial with
 | Some middle => RR.register_drives choices phase path suffix regs known store types middle
 | None => None end.
Proof.
 elim: prefix => [|head tail IH] initial; [reflexivity|].
 destruct head; cbn [cat RR.register_drives]; try exact (IH initial).
 all: repeat match goal with
 | |- context [if ?test then _ else _] => destruct test
 | |- context [match RF.formal_value ?a ?b ?c ?d ?e ?f ?g with _ => _ end] => destruct (RF.formal_value a b c d e f g)
 | |- context [match TE.find ?a ?b with _ => _ end] => destruct (TE.find a b)
 | |- context [match RF.choose_value ?a ?b ?c ?d ?e with _ => _ end] => destruct (RF.choose_value a b c d e)
 end; try reflexivity; apply IH.
Qed.

Lemma register_drives_append_success choices phase path prefix suffix regs known store types initial final :
 RR.register_drives choices phase path (prefix ++ suffix) regs known store types initial = Some final ->
 exists middle,
 RR.register_drives choices phase path prefix regs known store types initial = Some middle /\
 RR.register_drives choices phase path suffix regs known store types middle = Some final.
Proof.
 rewrite register_drives_append.
 case First: (RR.register_drives choices phase path prefix regs known store types initial) => [middle|] //.
 move=> Last. exists middle. split; [reflexivity|exact Last].
Qed.

Definition register_outside identifier (st : RC.stmt) : bool :=
 match st with Sfcnct sink _ | Sinvalid sink => identifier != sink | _ => true end.

Lemma register_drives_frame choices phase path statements regs known store types identifier :
 all (register_outside identifier) statements = true ->
 forall initial final,
 RR.register_drives choices phase path statements regs known store types initial = Some final ->
 Store.acc identifier final = Store.acc identifier initial.
Proof.
 elim: statements => [|head tail IH] /=.
 - move=> _ initial final Run. exact (f_equal (Store.acc identifier) (esym (Some_inj Run))).
 - move/andP => [Head Tail] initial final.
   destruct head; cbn [cat RR.register_drives]; try exact (IH Tail initial final).
   all: repeat match goal with
   | |- context [if ?test then _ else _] => destruct test
   | |- context [match RF.formal_value ?a ?b ?c ?d ?e ?f ?g with _ => _ end] => destruct (RF.formal_value a b c d e f g)
   | |- context [match TE.find ?a ?b with _ => _ end] => destruct (TE.find a b)
   | |- context [match RF.choose_value ?a ?b ?c ?d ?e with _ => _ end] => destruct (RF.choose_value a b c d e)
   end; try discriminate; move=> Run.
   all: try exact (IH Tail initial final Run).
   all: rewrite (IH Tail _ _ Run); apply Store.acc_upd_neq; exact Head.
Qed.

Lemma register_drives_head_connection choices phase path sink body suffix regs known store types initial final :
 sink \in regs ->
 RR.register_drives choices phase path (@Sfcnct VarOrder.T sink body :: suffix) regs known store types initial = Some final ->
 exists word,
 RC.ready body known = true /\
 RF.formal_value choices phase path (RF.ConnectionBody sink) body store types = Some word /\
 RR.register_drives choices phase path suffix regs known store types (Store.upd sink word initial) = Some final.
Proof.
 move=> Member. cbn [cat RR.register_drives]. rewrite Member.
 case Ready: (RC.ready body known); last discriminate.
 case Value: (RF.formal_value choices phase path (RF.ConnectionBody sink) body store types) => [word|] //.
 move=> Run. exists word. repeat split; assumption.
Qed.

Theorem register_drives_connection_projection choices phase path prefix suffix regs known store types
 initial final sink body :
 sink \in regs ->
 all (register_outside sink) suffix = true ->
 RR.register_drives choices phase path (prefix ++ @Sfcnct VarOrder.T sink body :: suffix)
 regs known store types initial = Some final ->
 exists word,
 RC.ready body known = true /\
 RF.formal_value choices phase path (RF.ConnectionBody sink) body store types = Some word /\
 Store.acc sink final = word.
Proof.
 move=> Member Outside Run.
 have [middle [Prefix Tail]] := register_drives_append_success choices phase path prefix
  (@Sfcnct VarOrder.T sink body :: suffix) regs known store types initial final Run.
 have [word [Ready [Value Suffix]]] := register_drives_head_connection choices phase path
 sink body suffix regs known store types middle final Member Tail.
 exists word. split; [exact Ready|]. split; [exact Value|].
 rewrite (register_drives_frame choices phase path suffix regs known store types sink Outside _ _ Suffix).
 exact (Store.acc_upd_eq (eqxx sink)).
Qed.

Print Assumptions register_drives_append.
Print Assumptions register_drives_frame.
Print Assumptions register_drives_connection_projection.
