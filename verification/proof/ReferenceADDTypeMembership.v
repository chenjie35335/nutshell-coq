From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone ReferenceADDNodes ReferenceADDOperandTypes.

Lemma reference_add_type_in_nodes statement :
 List.In statement reference_add_type_statements -> List.In statement reference_add_statements.
Proof.
 cbn [reference_add_type_statements List.In].
 intros Member. repeat destruct Member as [E|Member]; try contradiction;
 subst statement; unfold reference_add_statements;
 repeat (first [left; reflexivity | right]).
Qed.
Print Assumptions reference_add_type_in_nodes.
