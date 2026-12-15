From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit.

Module LoExecuteSamplesInversion.



Local Opaque firrtl.LoFormalCircuit.LoFormalCircuit.eval_module.

(* Invert a successful sampled execution before specializing to a large
   circuit. The resulting equations preserve the actual evaluator phases,
   module count, and resetting=false flag. *)
Lemma execute_samples_cons_inv choices index ms top sample samples state final :
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices index ms top (sample::samples) state = Some final ->
 exists next,
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) (size ms) ms top [::]
   state sample false = Some next /\
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices index.+1 ms top samples next = Some final.
Proof.
 cbn [firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples].
 destruct (firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) (size ms) ms top [::]
   state sample false) as [next|] eqn:Evaluation; [|discriminate].
 move=> Run. exists next. exact (conj Logic.eq_refl Run).
Qed.

Print Assumptions execute_samples_cons_inv.
End LoExecuteSamplesInversion.
