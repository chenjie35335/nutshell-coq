From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTIssueForwardingExclusion DUTSpecialSourceOperands DUTRFForwardedOperands DUTQueueOriginView.
Module DUTIssueSelectedOperands.
Definition selected_operand right ex wb store :=
 if is_zero (Store.acc (if right then 8102%num else 8103%num) store)
 then DUTRFForwardedOperands.DUTRFForwardedOperands.forwarded ex wb store right
 else low 64 (Store.acc (if right then 8088%num else 46143%num) store).
Theorem execute_issue_selected_operands choices initial_inputs initial k sample samples final :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0] (0%num) [::] [::] initial_inputs true = Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::NutCoreModel.lo_module_0] (0%num) (sample::samples) initial = Some final ->
 exists state, LoCircuit.LoCircuit.state_at [::] final = Some state /\
 (is_zero (Store.acc (8324%num) (LoCircuit.LoCircuit.current_values state)) = false ->
 exists ex1 wb1 ex2 wb2,
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits (LoCircuit.LoCircuit.current_values state) ex1 wb1 ex2 wb2 /\
 Store.acc (8326%num) (LoCircuit.LoCircuit.current_values state) = selected_operand false ex1 wb1 (LoCircuit.LoCircuit.current_values state) /\
 Store.acc (8325%num) (LoCircuit.LoCircuit.current_values state) = selected_operand true ex2 wb2 (LoCircuit.LoCircuit.current_values state)).
Proof.
 intros Initialize Run.
 have [state [Root Exclusion]]:=DUTIssueForwardingExclusion.DUTIssueForwardingExclusion.execute_issue_forwarding_exclusion choices initial_inputs initial k sample samples final Initialize Run.
 have [last [state2 [origins [Root2 [History Source]]]]]:=DUTQueueIssueDecodedPacket.DUTQueueIssueDecodedPacket.execute_issue_decoded_packet choices initial_inputs initial k sample samples final Initialize Run.
 rewrite Root in Root2. have Equal:=Some_inj Root2. subst state2.
 have [previous [inputs [view _]]]:=DUTQueueOriginView.DUTQueueOriginView.history_view _ _ _ _ History.
 have RootView:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view.
 rewrite Root in RootView. have Equal:=Some_inj RootView. subst state.
 exists (ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split; first exact Root.
 intro Issue. have [NoLeft NoRight]:=Exclusion Issue.
 have [id [second [store [Earlier [Capture [Fields [Left [Right [Kind1 Kind2]]]]]]]]]:=Source Issue.
 have [ex1 [wb1 [ex2 [wb2 [Bits [Register1 Register2]]]]]]:=DUTRFForwardedOperands.DUTRFForwardedOperands.actual_register_source_operands choices (LoFormalExpr.LoFormalExpr.Cycle last) previous inputs final view.
 exists ex1,wb1,ex2,wb2. split; first exact Bits. split.
 - unfold selected_operand. rewrite Kind1.
   destruct (DUTRawSourceKinds.DUTRawSourceKinds.kind1 second store) eqn:Kind.
   + have [EX WB]:=NoLeft Kind1. exact (DUTSpecialSourceOperands.DUTSpecialSourceOperands.left_special_operand view Kind1 EX WB).
   + exact (Register1 Kind1).
 - unfold selected_operand. rewrite Kind2.
   destruct (DUTRawSourceKinds.DUTRawSourceKinds.kind2 second store) eqn:Kind.
   + have [EX WB]:=NoRight Kind2. exact (DUTSpecialSourceOperands.DUTSpecialSourceOperands.right_special_operand view Kind2 EX WB).
   + exact (Register2 Kind2).
Qed.
Print Assumptions execute_issue_selected_operands.
End DUTIssueSelectedOperands.
