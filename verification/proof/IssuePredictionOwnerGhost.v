From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require EXIssuePNPCHistory EXFunctionHistory EXFunctionIssueWitness EXFunctionHistoryRaw EXWBCheckerOrderedHistory EXWBCheckerTokenOrder EXWBCheckerTokenStep DUTIssuePNPCContract ReferenceRFActiveEffectBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module IssuePredictionOwnerGhost.






(* Actual WB field7918 is NOT used: EX output8315 is Sinvalid. Preserve the
   original same-owner issue prediction in the existing issue ledger instead. *)
Definition predicted (stores:nat->option Store.t)(owner:nat):=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(NutProof.EXFunctionHistory.EXFunctionHistory.field_value 8140%num(stores owner)).
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Lemma alias_pending:List.In lo_module_0_stmt_16583(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member(129,71)Logic.eq_refl).
 - vm_compute. reflexivity.
Qed.
Lemma actual_alias {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 8376%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 8140%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 apply(NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8376%num 8140%num 39 alias_pending).
 exact(DUTIssuePNPCContract.DUTIssuePNPCContract.pc_type view 8376%num(or_intror(or_introl Logic.eq_refl))).
Qed.
Theorem recorded_alias choices k states tokens stores owner issue:
 NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->stores owner=Some issue ->
 Store.acc 8376%num issue=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 8140%num issue).
Proof.
 move=>History At.
 have[origins[_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have[older[inputs[past[prior[view[Prefix[Same Capture]]]]]]]:=Witness owner issue At.
 rewrite Same. exact(actual_alias view).
Qed.
Theorem same_owner_ex choices k previous inputs states tokens stores owner issue
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->stores owner=Some issue ->
 Store.acc 7674%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=predicted stores owner.
Proof.
 move=>History Slot At.
 have Source:=EXIssuePNPCHistory.EXIssuePNPCHistory.same_history choices k states tokens stores History(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view)owner Slot.
 unfold predicted. rewrite At in Source|-*.
 cbn[NutProof.EXFunctionHistory.EXFunctionHistory.field_value]in Source|-*.
 by rewrite(recorded_alias choices k states tokens stores owner issue History At)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Source.
Qed.
Theorem consumed_prediction_preserved choices k previous inputs states tokens stores owner issue
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->stores owner=Some issue ->
 is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc 8320%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=Some owner /\
 predicted(NutProof.EXFunctionHistory.EXFunctionHistory.record_issue k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)stores)owner=Store.acc 7674%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>History Slot At Reset Flush Consume.
 split.
 - by rewrite /NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens /= Reset Flush Consume Slot.
 - have[last Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices k states tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k states tokens stores History).
   have Bound:=proj1(proj2 Order).
   unfold predicted. rewrite(NutProof.EXFunctionHistory.EXFunctionHistory.record_issue_old k _ stores _ owner Bound Slot).
   symmetry. exact(same_owner_ex choices k previous inputs states tokens stores owner issue view History Slot At).
Qed.
Print Assumptions same_owner_ex.
Print Assumptions consumed_prediction_preserved.
End IssuePredictionOwnerGhost.
