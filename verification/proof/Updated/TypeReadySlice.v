From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import TypeFlowCertificates.
Module TypeReadySlice.
Fixpoint nodes (statements:seq LoCircuit.LoCircuit.stmt) (table:TE.env) :=
 match statements with
 | [::] => [::]
 | Snode sink body :: rest =>
   if type_dependencies_ready body table then
     Snode sink body :: nodes rest (TE.add sink (LoFirrtl.type_of_fexpr body table) table)
   else nodes rest table
 | _ :: rest => nodes rest table
 end.
Lemma member statements : forall table st,
 List.In st (nodes statements table) -> List.In st statements.
Proof.
 induction statements as [|head rest IH]; intros table st Member.
 - contradiction.
 - destruct head; cbn [nodes] in Member;
     try (right; eapply IH; exact Member).
   match type of Member with
   | context [if ?guard then _ else _] => destruct guard eqn:Ready
   end.
   + destruct Member as [Equal|Tail].
     * left. exact Equal.
     * right. eapply IH. exact Tail.
   + right. eapply IH. exact Member.
Qed.
Print Assumptions member.
End TypeReadySlice.
