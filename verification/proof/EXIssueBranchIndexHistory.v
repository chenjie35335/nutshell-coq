From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require EXFunctionHistory EXFunctionHistoryRaw EXWBCheckerOrderedHistory EXWBCheckerTokenOrder EXWBCheckerTokenStep EXWBCheckerTokenHistory DUTIssueBranchIndexContract ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module EXIssueBranchIndexHistory.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module H:=EXFunctionHistory.EXFunctionHistory.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Definition correspondence store tokens origins:Prop:=forall owner,T.ex_token tokens=Some owner ->
 Store.acc 7610%num store=C.fit(Fuint 4)(H.field_value 8344%num(origins owner)).
Lemma transition choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 Store.acc 7610%num(A.lane_store after)=
 if is_zero(Store.acc 8324%num(A.lane_store before))then C.fit(Fuint 4)(Store.acc 7610%num(A.lane_store before))
 else C.fit(Fuint 4)(Store.acc 8344%num(A.lane_store before)).
Proof.
 case Capture:(is_zero(Store.acc 8324%num(A.lane_store before))).
 - exact(DUTIssueBranchIndexContract.DUTIssueBranchIndexContract.issue_pc_hold_two_views choices p0 p1 older i0 s0 i1 s1 before after Capture).
 - exact(DUTIssueBranchIndexContract.DUTIssueBranchIndexContract.issue_pc_two_views choices p0 p1 older i0 s0 i1 s1 before after Capture).
Qed.
Lemma advance_correspondence choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1)k last tokens stores:
 EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.token_order k last tokens ->
 correspondence(A.lane_store before)tokens stores ->
 correspondence(A.lane_store after)(T.advance_tokens k(A.lane_store before)tokens)(H.record_issue k(A.lane_store before)stores).
Proof.
 move=>[_[Bound _]]Old. unfold correspondence,T.advance_tokens. cbn[T.ex_token]. move=>owner.
 have Next:=transition choices p0 p1 older i0 s0 i1 s1 before after.
 case:(is_zero(Store.acc 1297%num(A.lane_store before)));last discriminate.
 case:(is_zero(Store.acc 8381%num(A.lane_store before)));last discriminate.
 case Capture:(is_zero(Store.acc 8324%num(A.lane_store before))).
 - case:(is_zero(Store.acc 8256%num(A.lane_store before)));last discriminate.
   move=>Slot. rewrite Next Capture(Old owner Slot)(H.record_issue_old k _ stores _ owner Bound Slot).
   exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
 - move=>[= <-]. rewrite Next Capture(H.record_issue_new k _ stores Capture). reflexivity.
Qed.
Theorem same_history choices k states tokens stores:
 H.origin_history choices k states tokens stores ->forall root,C.state_at[::]states=Some root ->correspondence(C.current_values root)tokens stores.
Proof.
 move=>History. induction History as[initial_inputs initial k inputs states view Initialize Evaluate|k older i0 s0 i1 s1 tokens stores before after History IH Evaluate];move=>root Root.
 - unfold correspondence,EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens. cbn. intros;discriminate.
 - have Same:root=V.view_state after.
   { have Other:=V.view_root after. rewrite Root in Other. exact(Some_inj Other). } subst root.
   have[last Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices k s0 tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k s0 tokens stores History).
   exact(advance_correspondence choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after k last tokens stores Order(IH _ (V.view_root before))).
Qed.
Print Assumptions same_history.
End EXIssueBranchIndexHistory.
