From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTIssueNonRegisterIndices DUTZeroIndexForwarding DUTQueueOriginView.
Module DUTIssueForwardingExclusion.
Theorem execute_issue_forwarding_exclusion choices initial_inputs initial k sample samples final :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0] (0%num) [::] [::] initial_inputs true = Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::NutCoreModel.lo_module_0] (0%num) (sample::samples) initial = Some final ->
 exists state, LoCircuit.LoCircuit.state_at [::] final = Some state /\
 (is_zero (Store.acc (8324%num) (LoCircuit.LoCircuit.current_values state)) = false ->
 (Store.acc (8103%num) (LoCircuit.LoCircuit.current_values state) = [::true] ->
 Store.acc (46007%num) (LoCircuit.LoCircuit.current_values state) = [::false] /\
 Store.acc (46181%num) (LoCircuit.LoCircuit.current_values state) = [::false]) /\
 (Store.acc (8102%num) (LoCircuit.LoCircuit.current_values state) = [::true] ->
 Store.acc (46006%num) (LoCircuit.LoCircuit.current_values state) = [::false] /\
 Store.acc (46130%num) (LoCircuit.LoCircuit.current_values state) = [::false])).
Proof.
 intros Initialize Run.
 have [state [Root Indices]]:=DUTIssueNonRegisterIndices.DUTIssueNonRegisterIndices.execute_issue_nonregister_indices choices initial_inputs initial k sample samples final Initialize Run.
 have [last [state2 [origins [Root2 [History Source]]]]]:=DUTQueueIssueDecodedPacket.DUTQueueIssueDecodedPacket.execute_issue_decoded_packet choices initial_inputs initial k sample samples final Initialize Run.
 have [previous [inputs [view _]]]:=DUTQueueOriginView.DUTQueueOriginView.history_view _ _ _ _ History.
 have RootView:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view.
 rewrite Root in RootView. have Equal:=Some_inj RootView. subst state.
 exists (ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split; first exact Root.
 intro Issue. have [Left Right]:=Indices Issue. split.
 - intro Kind. have Zero:=Left Kind. split.
   + exact (DUTZeroIndexForwarding.DUTZeroIndexForwarding.zero_disables_46007 view Zero).
   + exact (DUTZeroIndexForwarding.DUTZeroIndexForwarding.zero_disables_46181 view Zero).
 - intro Kind. have Zero:=Right Kind. split.
   + exact (DUTZeroIndexForwarding.DUTZeroIndexForwarding.zero_disables_46006 view Zero).
   + exact (DUTZeroIndexForwarding.DUTZeroIndexForwarding.zero_disables_46130 view Zero).
Qed.
Print Assumptions execute_issue_forwarding_exclusion.
End DUTIssueForwardingExclusion.
