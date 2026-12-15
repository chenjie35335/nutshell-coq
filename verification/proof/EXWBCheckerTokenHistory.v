From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 ScoreboardFirstEdgeBase CheckerValidInitialization EXWBCheckerTokenStep
 EXValidFields EXValidBindings WBUControlFields WBUControlBindings
 LoExecuteSamplesInversion.
Module EXWBCheckerTokenHistory.






Definition empty_tokens := NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.Tokens None None None.
Local Opaque lo_module_0 lo_module_0_ports lo_module_0_stmts firrtl.LoFormalCircuit.LoFormalCircuit.eval_module
 firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.

(* Structural provenance only: each fresh number is the actual source view's
   Cycle number. No uniqueness, payload identity, or retirement theorem is
   asserted by this relation. All views are obtained from successful runs. *)
Inductive token_history (choices:firrtl.LoFormalExpr.LoFormalExpr.invalid_choices) : nat -> firrtl.LoCircuit.LoCircuit.circuit_state -> NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens -> Prop :=
| history_first : forall initial_inputs initial k inputs states
    (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k) initial inputs states),
    firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::]
      initial_inputs true = Some initial ->
    firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k) 1 [::lo_module_0] (0%num) [::]
      initial inputs false = Some states ->
    token_history choices k states empty_tokens
| history_next : forall k older i0 s0 i1 s1 t
    (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k) older i0 s0)
    (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1) s0 i1 s1),
    token_history choices k s0 t ->
    firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1) 1 [::lo_module_0] (0%num) [::]
      s0 i1 false = Some s1 ->
    token_history choices k.+1 s1 (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) t).

Lemma first_slot_validity choices initial_inputs initial k inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k) initial inputs states) :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::]
   initial_inputs true = Some initial ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) empty_tokens.
Proof.
 move=> Initialize.
 have [EX [WB _]] := ScoreboardFirstEdgeBase.ScoreboardFirstEdgeBase.first_edge_base
   choices initial_inputs initial (firrtl.LoFormalExpr.LoFormalExpr.Cycle k) inputs states view Initialize.
 have Checker := CheckerValidInitialization.CheckerValidInitialization.first_edge_reference_valid_zero
   choices initial_inputs initial (firrtl.LoFormalExpr.LoFormalExpr.Cycle k) inputs states view Initialize.
 have EXObserved : Store.acc (8009%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
   firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (7680%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply EXValidFields.EXValidFields.control_reference;
   [cbn [EXValidBindings.EXValidBindings.control_equation_statements List.In]; tauto |
    cbn [EXValidBindings.EXValidBindings.control_frontier List.In]; tauto]. }
 have WBObserved : Store.acc (7921%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
   firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (7568%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply WBUControlFields.WBUControlFields.control_reference;
   [cbn [WBUControlBindings.WBUControlBindings.control_equation_statements List.In]; tauto |
    cbn [WBUControlBindings.WBUControlBindings.control_frontier List.In]; tauto]. }
 unfold NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity, empty_tokens, NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.active.
 cbn [NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied].
 rewrite EXObserved WBObserved EX WB Checker. repeat split; reflexivity.
Qed.

Definition history_correspondence choices final : Prop :=
 exists k t state, token_history choices k final t /\
 firrtl.LoCircuit.LoCircuit.state_at [::] final = Some state /\ NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity (firrtl.LoCircuit.LoCircuit.current_values state) t.

Lemma execute_tail_tokens choices samples :
 forall k older inputs states final t
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k) older inputs states),
 token_history choices k states t ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) t ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices k.+1 [::lo_module_0] (0%num) samples states = Some final ->
 history_correspondence choices final.
Proof.
 elim: samples => [|sample samples IH] k older inputs states final t view History Valid.
 - cbn [firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples]. move=> [= <-]. exists k,t,(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
   exact (conj History (conj (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view) Valid)).
 - move=> Run.
   have [next [Evaluation Tail]] := LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv
     choices k.+1 [::lo_module_0] (0%num) sample samples states final Run.
   have [next_view _] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1) states sample next Evaluation.
   have NextValid := NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_preserves_slot_validity choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k) (firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)
     older inputs states sample next view next_view k t Valid.
   have NextHistory := history_next choices k older inputs states sample next t
     view next_view History Evaluation.
   exact (IH k.+1 states sample next final (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) t)
     next_view NextHistory NextValid Tail).
Qed.

(* Nonempty executions have a real first edge. Empty executions end at the
   Initial evaluator result and are covered separately by initialization
   lemmas; no Initial edge_view is manufactured here. *)
Theorem execute_nonempty_samples_tokens choices initial_inputs initial k sample samples final :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::]
   initial_inputs true = Some initial ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::lo_module_0] (0%num) (sample::samples) initial = Some final ->
 history_correspondence choices final.
Proof.
 move=> Initialize Run.
 have [states [Evaluation Tail]] := LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv
   choices k [::lo_module_0] (0%num) sample samples initial final Run.
 have [view _] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k) initial sample states Evaluation.
 have Valid := first_slot_validity choices initial_inputs initial k sample states view Initialize.
 have History := history_first choices initial_inputs initial k sample states view Initialize Evaluation.
 exact (execute_tail_tokens choices samples k initial sample states final empty_tokens
   view History Valid Tail).
Qed.
Print Assumptions first_slot_validity.
Print Assumptions execute_tail_tokens.
Print Assumptions execute_nonempty_samples_tokens.
End EXWBCheckerTokenHistory.
