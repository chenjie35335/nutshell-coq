From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import FastLoSegments NutCoreModel NutCoreSegmentCertificates ReferenceAddPathTypeMembers OriginalX0Assertion OriginalALUAssertion.
From NutProof Require BranchRecordedImmediate EXIssuePayloadHistory JALRTargetSelectionBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone ReferenceRFActiveEffectBindings.
Module EXRecordedBranchImmediate.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module H:=EXFunctionHistory.EXFunctionHistory.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Definition connections:seq C.stmt:=[::lo_module_0_stmt_21940;lo_module_0_stmt_56529].
Definition positions:seq(nat*nat):=[::(171,52);(441,81)].
Lemma sources:connections=map ReferenceAddPathTypeMembers.reference_type_position_statement positions.
Proof. vm_compute;reflexivity. Qed.
Lemma valid:all ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filters:all x0_pending_filter connections=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wire_initial:TE.vtyp 7954%num(C.type_env lo_module_0_ports nut_segment_declarations)=Fuint 64.
Proof. vm_compute;reflexivity. Qed.
Lemma wire_frame:all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside 7954%num)lo_module_0_stmts=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids.
Lemma pending st:List.In st connections ->List.In st(C.pending lo_module_0_stmts).
Proof.
 move=>Member. have Full:List.In st lo_module_0_stmts.
 { move:Member. rewrite sources. move=>Member.
   apply List.in_map_iff in Member as[pos[Same At]]. subst st.
   exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member pos(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ valid At)). }
 unfold C.pending. apply List.filter_In. split;first exact Full.
 exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filters Member).
Qed.
Local Opaque lo_module_0_stmts C.pending TE.vtyp Store.acc.
Theorem actual_route {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 41576%num(A.lane_store view)=C.fit(Fuint 64)(Store.acc 7570%num(A.lane_store view)).
Proof.
 have T7954:TE.vtyp 7954%num(V.view_types view)=Fuint 64.
 { apply A.lane_type_from_frame.
   - rewrite type_env_filter nut_segment_declarations_correct. exact wire_initial.
   - exact wire_frame. }
 have T41576:=JALRTargetSelectionBindings.JALRTargetSelectionBindings.frontier_type view 41576%num(Fuint 64)ltac:(cbn[JALRTargetSelectionBindings.JALRTargetSelectionBindings.frontier List.In];tauto).
 have First:=A.lane_reference_connection view 41576%num 7954%num 64 ltac:(apply pending;cbn[connections List.In];tauto)T41576.
 have Second:=A.lane_reference_connection view 7954%num 7570%num 64 ltac:(apply pending;cbn[connections List.In];tauto)T7954.
 by rewrite First Second P.fit_idempotent.
Qed.
Theorem same_owner choices k states tokens stores
 (History:H.origin_history choices k states tokens stores)previous inputs
 (view:V.edge_view choices(F.Cycle k)previous inputs states)owner issue:
 T.ex_token tokens=Some owner ->stores owner=Some issue ->
 Store.acc 41576%num(A.lane_store view)=C.fit(Fuint 64)(Store.acc 8088%num issue).
Proof.
 move=>Slot At.
 have Current:=EXIssuePayloadHistory.EXIssuePayloadHistory.same_issue_history_payload choices k states tokens stores History _(V.view_root view).
 have Imm:=Current 1 Logic.eq_refl owner Slot.
 rewrite At in Imm.
 cbn[EXIssuePayloadHistory.EXIssuePayloadHistory.sink EXIssuePayloadHistory.EXIssuePayloadHistory.source EXIssuePayloadHistory.EXIssuePayloadHistory.width H.field_value]in Imm.
 have Input:=BranchRecordedImmediate.BranchRecordedImmediate.capture_input choices k states tokens stores History owner issue At.
 by rewrite(actual_route view)Imm Input !P.fit_idempotent.
Qed.
Print Assumptions same_owner.
End EXRecordedBranchImmediate.
