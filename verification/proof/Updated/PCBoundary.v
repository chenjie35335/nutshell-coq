From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import LoCircuit LoFormalCircuit.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import CheckerSnapshot CheckerRows PCPortHistory.
Module PCBoundary.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module S := CheckerSnapshot.CheckerSnapshot.
Import CheckerRows.CheckerRows.
Definition not_checked choices inputs result :=
 forall state, C.state_at [::] (C.final_state result)=Some state ->
 ~ enabled PC_now choices (R.observation_phase inputs) state.
Definition supported choices inputs result :=
 not_checked choices inputs result \/ PCPortHistory.PCPortHistory.supported choices inputs.
Theorem assertion77 choices inputs result :
 generated_lo_run choices inputs=Some result -> supported choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_10_77 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run [Off|Track].
 - have [state [te Snap]] := S.observed choices inputs result Run.
   apply (from_operands Snap PC_now ltac:(do 71 right;by left)).
   move=> On. exact (False_ind _ (Off state (S.root Snap) On)).
 - exact (PCPortHistory.PCPortHistory.assertion77 choices inputs result Run Track).
Qed.
Print Assumptions assertion77.
End PCBoundary.
