From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
Module LoExecuteSamplesAppend.
Module R:=LoFormalCircuit.LoFormalCircuit.
Local Opaque R.eval_module.
Lemma execute_append choices modules top prefix : forall index initial suffix,
 R.execute_samples choices index modules top (prefix++suffix) initial=
 match R.execute_samples choices index modules top prefix initial with
 | Some middle=>R.execute_samples choices (index+size prefix) modules top suffix middle
 | None=>None end.
Proof.
 induction prefix as [|sample prefix IH]; intros index initial suffix.
 - cbn [cat R.execute_samples size]. by rewrite addn0.
 - cbn [cat R.execute_samples size].
   destruct (R.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle index) (size modules) modules top [::] initial sample false) as [next|] eqn:Evaluation; last reflexivity.
   rewrite IH addSnnS. reflexivity.
Qed.
Print Assumptions execute_append.
End LoExecuteSamplesAppend.
