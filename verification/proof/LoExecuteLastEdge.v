From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExecuteSamplesInversion.
Module LoExecuteLastEdge.


Theorem nonempty_last_evaluation choices modules top samples : forall index sample initial final,
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices index modules top (sample::samples) initial=Some final ->
 exists last previous input,firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle last) (size modules) modules top [::] previous input false=Some final.
Proof.
 induction samples as [|next_sample samples IH]; move=> index sample initial final Run.
 - have [next [Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
   cbn [firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples] in Tail. inversion Tail; subst next.
   exists index,initial,sample. exact Evaluate.
 - have [next [Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
   exact (IH index.+1 next_sample next final Tail).
Qed.
Print Assumptions nonempty_last_evaluation.
End LoExecuteLastEdge.
