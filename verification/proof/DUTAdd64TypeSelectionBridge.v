From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone DUTAdd64SelectionEvaluation DUTAdd64SelectionTypes.

Lemma add64_type_in_selection statement :
 List.In statement NutProof.DUTAdd64SelectionTypes.DUTAdd64SelectionTypes.add64_type_statements -> List.In statement add64_selection_statements.
Proof.
 cbn [NutProof.DUTAdd64SelectionTypes.DUTAdd64SelectionTypes.add64_type_statements List.In].
 intros Member. repeat destruct Member as [E|Member]; try contradiction;
 subst statement; unfold add64_selection_statements;
 repeat (first [left; reflexivity | right]).
Qed.
Lemma add64_selection_has_type_equations choices phase types store :
 add64_selection_equations choices phase types store ->
 NutProof.DUTAdd64SelectionTypes.DUTAdd64SelectionTypes.add64_type_equations choices phase [::] types store.
Proof.
 move=> Equations. unfold NutProof.DUTAdd64SelectionTypes.DUTAdd64SelectionTypes.add64_type_equations.
 apply List.Forall_forall. intros statement Member.
 apply (proj1 (List.Forall_forall _ _) Equations).
 exact (add64_type_in_selection _ Member).
Qed.
Print Assumptions add64_selection_has_type_equations.
