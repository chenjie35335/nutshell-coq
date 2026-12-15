From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit LoVerification
  LoFormalExpr LoFormalVerification.





Definition instance_free (statements : seq firrtl.LoCircuit.LoCircuit.stmt) : bool :=
  all (fun statement => match statement with Sinst _ => false | _ => true end) statements.

Lemma instance_free_child_module statements :
  instance_free statements -> forall identifier, firrtl.LoVerification.LoVerification.child_module identifier statements = None.
Proof.
  elim: statements => [|statement statements IH] /=; first by move=> _ identifier.
  rewrite /instance_free /=. move/andP => [Head Tail] identifier.
  destruct statement; cbn in *; try discriminate; exact (IH Tail identifier).
Qed.

Lemma instance_free_module_path top modules ports statements path :
  firrtl.LoCircuit.LoCircuit.find_module top modules = Some (@FInmod VarOrder.T top ports statements) ->
  instance_free statements ->
  firrtl.LoVerification.LoVerification.module_at modules top path = Some top -> path = [::].
Proof.
  move=> Found Free. destruct path as [|identifier path]; first reflexivity.
  cbn [firrtl.LoVerification.LoVerification.module_at]. rewrite Found (instance_free_child_module _ Free identifier).
  discriminate.
Qed.

Theorem instance_free_all_instances_at_root top modules ports statements
  index choices phase enable predicate states :
  firrtl.LoCircuit.LoCircuit.find_module top modules = Some (@FInmod VarOrder.T top ports statements) ->
  instance_free statements ->
  (firrtl.LoFormalVerification.LoFormalVerification.all_instances (@Fcircuit VarOrder.T top modules) top index choices phase
      enable predicate states <->
   match firrtl.LoCircuit.LoCircuit.state_at [::] states with
   | Some state => firrtl.LoFormalVerification.LoFormalVerification.local_property index choices phase [::] ports statements
       enable predicate state
   | None => False
   end).
Proof.
  move=> Found Free. unfold firrtl.LoFormalVerification.LoFormalVerification.all_instances. split.
  - move=> Instances. specialize (Instances [::] (Coq.Init.Logic.eq_refl _)).
    by rewrite Found in Instances.
  - move=> Root path At.
    have Empty : path = [::].
    { eapply instance_free_module_path; eassumption. }
    subst path. by rewrite Found.
Qed.

Print Assumptions instance_free_module_path.
Print Assumptions instance_free_all_instances_at_root.
