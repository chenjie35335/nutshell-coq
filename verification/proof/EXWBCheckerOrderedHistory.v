From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane
 EXWBCheckerTokenStep EXWBCheckerTokenHistory EXWBCheckerTokenOrder.
Module EXWBCheckerOrderedHistory.



Local Opaque lo_module_0 lo_module_0_ports lo_module_0_stmts firrtl.LoFormalCircuit.LoFormalCircuit.eval_module.

(* Lift the ghost ordering through the actual execution provenance relation.
   This does not identify token payloads with ISA effects or turn checker
   validity into an architectural retirement event. *)
Theorem token_history_has_order choices k states tokens :
 EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.token_history choices k states tokens ->
 exists last, EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.token_order k last tokens.
Proof.
 intro History.
 induction History as
   [initial_inputs initial k inputs states view Initialize Evaluate
   |k older i0 s0 i1 s1 t v0 v1 History IH Evaluate].
 - exists None. exact (EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.empty_token_order k).
 - destruct IH as [last Order].
   exists (EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.remember_checker last t).
   exact (EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.advance_preserves_token_order k (ActualRegisterLane.ActualRegisterLane.lane_store v0) last t Order).
Qed.

Definition ordered_correspondence choices final : Prop :=
 exists k t state last,
 EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.token_history choices k final t /\
 firrtl.LoCircuit.LoCircuit.state_at [::] final = Some state /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity (firrtl.LoCircuit.LoCircuit.current_values state) t /\
 EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.token_order k last t.

Theorem history_correspondence_has_order choices final :
 EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.history_correspondence choices final -> ordered_correspondence choices final.
Proof.
 intros [k [t [state [History [Root Valid]]]]].
 destruct (token_history_has_order choices k final t History) as [last Order].
 exists k, t, state, last.
 exact (conj History (conj Root (conj Valid Order))).
Qed.

Theorem execute_nonempty_samples_ordered choices initial_inputs initial k sample samples final :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::]
   initial_inputs true = Some initial ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::lo_module_0] (0%num) (sample::samples) initial = Some final ->
 ordered_correspondence choices final.
Proof.
 intros Initialize Run.
 apply history_correspondence_has_order.
 exact (EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.execute_nonempty_samples_tokens choices initial_inputs initial k sample samples final
   Initialize Run).
Qed.
Print Assumptions token_history_has_order.
Print Assumptions history_correspondence_has_order.
Print Assumptions execute_nonempty_samples_ordered.
End EXWBCheckerOrderedHistory.
