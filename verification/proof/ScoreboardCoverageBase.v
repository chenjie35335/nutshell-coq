From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel PipelineValidInitialization.
Module ScoreboardCoverageBase.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module R := LoFormalCircuit.LoFormalCircuit.
Definition resident_writer (s:Store.t) valid wen dest (index:nat) : Prop :=
 is_zero (C.fit (Fuint 1) (Store.acc valid s)) = false /\
 is_zero (C.fit (Fuint 1) (Store.acc wen s)) = false /\
 C.fit (Fuint 5) (Store.acc dest s) = from_nat 5 index.
(* One-way local coverage, not busy iff writer. Raw EX write intent is
   conservative; WB uses its captured effective write intent. *)
Definition pipeline_busy_coverage (s:Store.t) : Prop :=
 forall index, 0 < index -> index < 32 ->
 (resident_writer s (7680%num) (7588%num) (7586%num) index \/
  resident_writer s (7568%num) (7476%num) (7474%num) index) ->
 nth false (Store.acc (45968%num) s) index = true.
Theorem initial_pipeline_busy_coverage choices inputs states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, C.state_at [::] states = Some state /\
 pipeline_busy_coverage (C.current_values state).
Proof.
 move=> Run.
 have [state [Root [EX _]]] := PipelineValidInitialization.PipelineValidInitialization.initial_ex_valid_zero choices inputs states Run.
 have [wbstate [WBRoot [WB _]]] := PipelineValidInitialization.PipelineValidInitialization.initial_wb_valid_zero choices inputs states Run.
 rewrite Root in WBRoot. have Equal := Some_inj WBRoot. subst wbstate.
 exists state. split; first exact Root.
 move=> index Nonzero Bound Writer.
 destruct Writer as [[Live _]|[Live _]].
 - rewrite EX in Live. discriminate Live.
 - rewrite WB in Live. discriminate Live.
Qed.
Print Assumptions initial_pipeline_busy_coverage.
End ScoreboardCoverageBase.
