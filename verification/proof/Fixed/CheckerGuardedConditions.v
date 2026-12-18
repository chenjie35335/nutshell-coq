From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import LoRootInstances.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot.

Module CheckerGuardedConditions.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module S := CheckerSnapshot.CheckerSnapshot.
Import CheckerRows.CheckerRows.

(* The existing checker enable is retained exactly. A protocol obligation
   only restricts observations at which that checker actually runs. This
   does not establish the protocol on active observations. *)
Definition applies r choices inputs result (condition : Prop) :=
 forall state, C.state_at [::] (C.final_state result) = Some state ->
 enabled r choices (R.observation_phase inputs) state -> condition.

Theorem lift r choices inputs result (condition : Prop) :
 generated_lo_run choices inputs = Some result ->
 (condition -> property r choices (R.observation_phase inputs) (C.final_state result)) ->
 applies r choices inputs result condition ->
 property r choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Checked Need.
 have [state [te Snap]] := S.observed choices inputs result Run.
 have Bridge := instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts (number r) choices (R.observation_phase inputs)
   (enable r) (@Eref VarOrder.T (sink r)) (C.final_state result)
   nutcore_top_lookup nutcore_instance_free.
 apply (proj2 Bridge). rewrite (S.root Snap). move=> On.
 have Already := Checked (Need state (S.root Snap) On).
 have AtRoot := proj1 Bridge Already.
 rewrite (S.root Snap) in AtRoot. exact (AtRoot On).
Qed.
Print Assumptions lift.
End CheckerGuardedConditions.
