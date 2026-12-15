From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceRFActiveEffectBindings DUTIssuePCContract EXFunctionIssueWitness EXIssuePayloadHistory.
Module IssuePacketPCOwnerChain.




Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma pc_alias_pending:List.In lo_module_0_stmt_16582(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member(129,70)Logic.eq_refl).
 - vm_compute. reflexivity.
Qed.
Theorem actual_alias {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 8377%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 8141%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 apply(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8377%num 8141%num 39 pc_alias_pending).
 exact(DUTIssuePCContract.DUTIssuePCContract.pc_type view 8377%num(or_intror(or_introl Logic.eq_refl))).
Qed.
Theorem recorded_alias choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)owner issue:
 stores owner=Some issue ->Store.acc 8377%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 8141%num issue).
Proof.
 move=>At.
 have[origins[_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have[older[inputs[past[prior[view[Prefix[Same Capture]]]]]]]:=Witness owner issue At.
 rewrite Same. exact(actual_alias view).
Qed.
Theorem same_owner_ex_pc choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner issue:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->stores owner=Some issue ->
 Store.acc 7676%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 8141%num issue).
Proof.
 move=>History Slot At.
 have Payload:=EXIssuePayloadHistory.EXIssuePayloadHistory.same_issue_history_payload choices k states tokens stores History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have PC:=Payload 0 Logic.eq_refl owner Slot.
 rewrite At in PC. cbn[EXIssuePayloadHistory.EXIssuePayloadHistory.sink EXIssuePayloadHistory.EXIssuePayloadHistory.source EXIssuePayloadHistory.EXIssuePayloadHistory.width EXFunctionHistory.EXFunctionHistory.field_value]in PC.
 rewrite(recorded_alias choices k states tokens stores History owner issue At)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in PC.
 exact PC.
Qed.
End IssuePacketPCOwnerChain.
