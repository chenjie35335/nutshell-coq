From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require EXFunctionHistory EXFunctionHistoryRaw EXWBCheckerOrderedHistory EXWBCheckerTokenOrder EXWBCheckerTokenStep EXWBCheckerTokenHistory DUTIssueBranchIndexContract ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module EXIssueBranchIndexHistory.





Definition correspondence store tokens origins:Prop:=forall owner,NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 Store.acc 7610%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(NutProof.EXFunctionHistory.EXFunctionHistory.field_value 8344%num(origins owner)).
Lemma transition choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 7610%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=
 if is_zero(Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 7610%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))
 else firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 8344%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 case Capture:(is_zero(Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))).
 - exact(DUTIssueBranchIndexContract.DUTIssueBranchIndexContract.issue_pc_hold_two_views choices p0 p1 older i0 s0 i1 s1 before after Capture).
 - exact(DUTIssueBranchIndexContract.DUTIssueBranchIndexContract.issue_pc_two_views choices p0 p1 older i0 s0 i1 s1 before after Capture).
Qed.
Lemma advance_correspondence choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)k last tokens stores:
 EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.token_order k last tokens ->
 correspondence(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens stores ->
 correspondence(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)(NutProof.EXFunctionHistory.EXFunctionHistory.record_issue k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)stores).
Proof.
 move=>[_[Bound _]]Old. unfold correspondence,NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens. cbn[NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token]. move=>owner.
 have Next:=transition choices p0 p1 older i0 s0 i1 s1 before after.
 case:(is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)));last discriminate.
 case:(is_zero(Store.acc 8381%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)));last discriminate.
 case Capture:(is_zero(Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))).
 - case:(is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)));last discriminate.
   move=>Slot. rewrite Next Capture(Old owner Slot)(NutProof.EXFunctionHistory.EXFunctionHistory.record_issue_old k _ stores _ owner Bound Slot).
   exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
 - move=>[= <-]. rewrite Next Capture(NutProof.EXFunctionHistory.EXFunctionHistory.record_issue_new k _ stores Capture). reflexivity.
Qed.
Theorem same_history choices k states tokens stores:
 NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->forall root,firrtl.LoCircuit.LoCircuit.state_at[::]states=Some root ->correspondence(firrtl.LoCircuit.LoCircuit.current_values root)tokens stores.
Proof.
 move=>History. induction History as[initial_inputs initial k inputs states view Initialize Evaluate|k older i0 s0 i1 s1 tokens stores before after History IH Evaluate];move=>root Root.
 - unfold correspondence,EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens. cbn. intros;discriminate.
 - have Same:root=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after.
   { have Other:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root after. rewrite Root in Other. exact(Some_inj Other). } subst root.
   have[last Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices k s0 tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k s0 tokens stores History).
   exact(advance_correspondence choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after k last tokens stores Order(IH _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before))).
Qed.
Print Assumptions same_history.
End EXIssueBranchIndexHistory.
