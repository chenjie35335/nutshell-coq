From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require EXIssuePNPCHistory EXFunctionHistory EXFunctionIssueWitness EXFunctionHistoryRaw EXWBCheckerOrderedHistory EXWBCheckerTokenOrder EXWBCheckerTokenStep DUTIssuePNPCContract ReferenceRFActiveEffectBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module IssuePredictionOwnerGhost.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module H:=EXFunctionHistory.EXFunctionHistory.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
(* Actual WB field7918 is NOT used: EX output8315 is Sinvalid. Preserve the
   original same-owner issue prediction in the existing issue ledger instead. *)
Definition predicted (stores:nat->option Store.t)(owner:nat):=C.fit(Fuint 39)(H.field_value 8140%num(stores owner)).
Local Opaque lo_module_0_stmts C.reg_ids C.type_env.
Lemma alias_pending:List.In lo_module_0_stmt_16583(C.pending lo_module_0_stmts).
Proof.
 unfold C.pending. apply List.filter_In. split.
 - exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member(129,71)Logic.eq_refl).
 - vm_compute. reflexivity.
Qed.
Lemma actual_alias {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 8376%num(A.lane_store view)=C.fit(Fuint 39)(Store.acc 8140%num(A.lane_store view)).
Proof.
 apply(A.lane_reference_connection view 8376%num 8140%num 39 alias_pending).
 exact(DUTIssuePNPCContract.DUTIssuePNPCContract.pc_type view 8376%num(or_intror(or_introl Logic.eq_refl))).
Qed.
Theorem recorded_alias choices k states tokens stores owner issue:
 H.origin_history choices k states tokens stores ->stores owner=Some issue ->
 Store.acc 8376%num issue=C.fit(Fuint 39)(Store.acc 8140%num issue).
Proof.
 move=>History At.
 have[origins[_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have[older[inputs[past[prior[view[Prefix[Same Capture]]]]]]]:=Witness owner issue At.
 rewrite Same. exact(actual_alias view).
Qed.
Theorem same_owner_ex choices k previous inputs states tokens stores owner issue
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 H.origin_history choices k states tokens stores ->T.ex_token tokens=Some owner ->stores owner=Some issue ->
 Store.acc 7674%num(A.lane_store view)=predicted stores owner.
Proof.
 move=>History Slot At.
 have Source:=EXIssuePNPCHistory.EXIssuePNPCHistory.same_history choices k states tokens stores History(V.view_state view)(V.view_root view)owner Slot.
 unfold predicted. rewrite At in Source|-*.
 cbn[H.field_value]in Source|-*.
 by rewrite(recorded_alias choices k states tokens stores owner issue History At)P.fit_idempotent in Source.
Qed.
Theorem consumed_prediction_preserved choices k previous inputs states tokens stores owner issue
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 H.origin_history choices k states tokens stores ->T.ex_token tokens=Some owner ->stores owner=Some issue ->
 is_zero(Store.acc 1297%num(A.lane_store view))=true ->is_zero(Store.acc 8320%num(A.lane_store view))=true ->
 is_zero(Store.acc 8256%num(A.lane_store view))=false ->
 T.wb_token(T.advance_tokens k(A.lane_store view)tokens)=Some owner /\
 predicted(H.record_issue k(A.lane_store view)stores)owner=Store.acc 7674%num(A.lane_store view).
Proof.
 move=>History Slot At Reset Flush Consume.
 split.
 - by rewrite /T.advance_tokens /= Reset Flush Consume Slot.
 - have[last Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices k states tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k states tokens stores History).
   have Bound:=proj1(proj2 Order).
   unfold predicted. rewrite(H.record_issue_old k _ stores _ owner Bound Slot).
   symmetry. exact(same_owner_ex choices k previous inputs states tokens stores owner issue view History Slot At).
Qed.
Print Assumptions same_owner_ex.
Print Assumptions consumed_prediction_preserved.
End IssuePredictionOwnerGhost.
