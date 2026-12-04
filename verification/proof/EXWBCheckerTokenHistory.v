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
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module R := LoFormalCircuit.LoFormalCircuit.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module T := EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Definition empty_tokens := T.Tokens None None None.
Local Opaque lo_module_0 lo_module_0_ports lo_module_0_stmts R.eval_module
 C.pending C.reg_ids C.type_env.

(* Structural provenance only: each fresh number is the actual source view's
   Cycle number. No uniqueness, payload identity, or retirement theorem is
   asserted by this relation. All views are obtained from successful runs. *)
Inductive token_history (choices:F.invalid_choices) : nat -> C.circuit_state -> T.tokens -> Prop :=
| history_first : forall initial_inputs initial k inputs states
    (view:V.edge_view choices (F.Cycle k) initial inputs states),
    R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::]
      initial_inputs true = Some initial ->
    R.eval_module choices (F.Cycle k) 1 [::lo_module_0] (0%num) [::]
      initial inputs false = Some states ->
    token_history choices k states empty_tokens
| history_next : forall k older i0 s0 i1 s1 t
    (v0:V.edge_view choices (F.Cycle k) older i0 s0)
    (v1:V.edge_view choices (F.Cycle k.+1) s0 i1 s1),
    token_history choices k s0 t ->
    R.eval_module choices (F.Cycle k.+1) 1 [::lo_module_0] (0%num) [::]
      s0 i1 false = Some s1 ->
    token_history choices k.+1 s1 (T.advance_tokens k (L.lane_store v0) t).

Lemma first_slot_validity choices initial_inputs initial k inputs states
 (view:V.edge_view choices (F.Cycle k) initial inputs states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::]
   initial_inputs true = Some initial ->
 T.slot_validity (L.lane_store view) empty_tokens.
Proof.
 move=> Initialize.
 have [EX [WB _]] := ScoreboardFirstEdgeBase.ScoreboardFirstEdgeBase.first_edge_base
   choices initial_inputs initial (F.Cycle k) inputs states view Initialize.
 have Checker := CheckerValidInitialization.CheckerValidInitialization.first_edge_reference_valid_zero
   choices initial_inputs initial (F.Cycle k) inputs states view Initialize.
 have EXObserved : Store.acc (8009%num) (L.lane_store view) =
   C.fit (Fuint 1) (Store.acc (7680%num) (L.lane_store view)).
 { apply EXValidFields.EXValidFields.control_reference;
   [cbn [EXValidBindings.EXValidBindings.control_equation_statements List.In]; tauto |
    cbn [EXValidBindings.EXValidBindings.control_frontier List.In]; tauto]. }
 have WBObserved : Store.acc (7921%num) (L.lane_store view) =
   C.fit (Fuint 1) (Store.acc (7568%num) (L.lane_store view)).
 { apply WBUControlFields.WBUControlFields.control_reference;
   [cbn [WBUControlBindings.WBUControlBindings.control_equation_statements List.In]; tauto |
    cbn [WBUControlBindings.WBUControlBindings.control_frontier List.In]; tauto]. }
 unfold T.slot_validity, empty_tokens, T.active.
 cbn [T.ex_token T.wb_token T.checker_token T.occupied].
 rewrite EXObserved WBObserved EX WB Checker. repeat split; reflexivity.
Qed.

Definition history_correspondence choices final : Prop :=
 exists k t state, token_history choices k final t /\
 C.state_at [::] final = Some state /\ T.slot_validity (C.current_values state) t.

Lemma execute_tail_tokens choices samples :
 forall k older inputs states final t
 (view:V.edge_view choices (F.Cycle k) older inputs states),
 token_history choices k states t ->
 T.slot_validity (L.lane_store view) t ->
 R.execute_samples choices k.+1 [::lo_module_0] (0%num) samples states = Some final ->
 history_correspondence choices final.
Proof.
 elim: samples => [|sample samples IH] k older inputs states final t view History Valid.
 - cbn [R.execute_samples]. move=> [= <-]. exists k,t,(V.view_state view).
   exact (conj History (conj (V.view_root view) Valid)).
 - move=> Run.
   have [next [Evaluation Tail]] := LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv
     choices k.+1 [::lo_module_0] (0%num) sample samples states final Run.
   have [next_view _] := V.successful_edge_view choices (F.Cycle k.+1) states sample next Evaluation.
   have NextValid := T.advance_preserves_slot_validity choices (F.Cycle k) (F.Cycle k.+1)
     older inputs states sample next view next_view k t Valid.
   have NextHistory := history_next choices k older inputs states sample next t
     view next_view History Evaluation.
   exact (IH k.+1 states sample next final (T.advance_tokens k (L.lane_store view) t)
     next_view NextHistory NextValid Tail).
Qed.

(* Nonempty executions have a real first edge. Empty executions end at the
   Initial evaluator result and are covered separately by initialization
   lemmas; no Initial edge_view is manufactured here. *)
Theorem execute_nonempty_samples_tokens choices initial_inputs initial k sample samples final :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::]
   initial_inputs true = Some initial ->
 R.execute_samples choices k [::lo_module_0] (0%num) (sample::samples) initial = Some final ->
 history_correspondence choices final.
Proof.
 move=> Initialize Run.
 have [states [Evaluation Tail]] := LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv
   choices k [::lo_module_0] (0%num) sample samples initial final Run.
 have [view _] := V.successful_edge_view choices (F.Cycle k) initial sample states Evaluation.
 have Valid := first_slot_validity choices initial_inputs initial k sample states view Initialize.
 have History := history_first choices initial_inputs initial k sample states view Initialize Evaluation.
 exact (execute_tail_tokens choices samples k initial sample states final empty_tokens
   view History Valid Tail).
Qed.
Print Assumptions first_slot_validity.
Print Assumptions execute_tail_tokens.
Print Assumptions execute_nonempty_samples_tokens.
End EXWBCheckerTokenHistory.
