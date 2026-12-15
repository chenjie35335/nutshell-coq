From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import EXWBCheckerTokenHistory.
Module EXTokenHistoryValidity.




Local Opaque NutCoreModel.lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem history_slot_validity choices k states tokens :
 NutProof.EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.token_history choices k states tokens ->
 forall state,firrtl.LoCircuit.LoCircuit.state_at [::] states=Some state -> NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity (firrtl.LoCircuit.LoCircuit.current_values state) tokens.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate |
 k older i0 s0 i1 s1 tokens v0 v1 History IH Evaluate]; move=> state Root.
 - have Same : state=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
   { have Other:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Other. exact (Some_inj Other). }
   subst state. exact (NutProof.EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.first_slot_validity choices initial_inputs initial k inputs states view Initialize).
 - have Same : state=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1.
   { have Other:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v1. rewrite Root in Other. exact (Some_inj Other). }
   subst state.
   exact (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_preserves_slot_validity choices (LoFormalExpr.LoFormalExpr.Cycle k) (LoFormalExpr.LoFormalExpr.Cycle k.+1) older i0 s0 i1 s1 v0 v1 k tokens (IH _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0))).
Qed.
Print Assumptions history_slot_validity.
End EXTokenHistoryValidity.
