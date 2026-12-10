From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic FastLoSegments NutCoreSegmentCertificates OriginalX0Assertion DUTAdd64Membership X0ConnectionEquations ActualRegisterLane ActualFlatEdgeView PipelineFlushBindings PipelineFlushCoherence.
From NutProof Require EXIssueSurvivalWindow.
Module EXForwardFlushEquality.
Definition statements:seq(fstmt VarOrder.T):=[::lo_module_0_stmt_56238;lo_module_0_stmt_56531;lo_module_0_stmt_56106].
Definition positions:seq nat:=[::56238;56531;56106].
Lemma slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filters:all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma pending st:List.In st statements ->List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 intro Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite <-slice in Member. apply(selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts positions).
   + intros n InN. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds InN).
   + exact Member.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filters Member).
Qed.
Lemma initial_type:TE.vtyp(7951%num)(LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frame:all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside(7951%num))lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Theorem ex_wb_flush_equal {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc(7951%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc(8320%num)(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have T:TE.vtyp(7951%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
   - rewrite type_env_filter nut_segment_declarations_correct. exact initial_type.
   - exact type_frame. }
 have P0:List.In lo_module_0_stmt_56238(LoCircuit.LoCircuit.pending lo_module_0_stmts) by apply pending;left;reflexivity.
 have P1:List.In lo_module_0_stmt_56531(LoCircuit.LoCircuit.pending lo_module_0_stmts) by apply pending;right;left;reflexivity.
 have P2:List.In lo_module_0_stmt_56106(LoCircuit.LoCircuit.pending lo_module_0_stmts) by apply pending;right;right;left;reflexivity.
 have Eq1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view(7951%num)(7950%num)1 P1 T.
 have [_ [w0[Eval0 Eq0]]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ P0.
 have [_ [w2[Eval2 Eq2]]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ P2.
 change(Some(extract 1 1(Store.acc(1072%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)))=Some w0)in Eval0.
 change(Some(extract 1 1(Store.acc(1072%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)))=Some w2)in Eval2.
 have Same:w0=w2 by exact(Some_inj(Logic.eq_trans(Logic.eq_sym Eval0)Eval2)).
 subst w2.
 change(Store.acc(7950%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)w0)in Eq0.
 change(Store.acc(8320%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)w0)in Eq2.
 rewrite Eq1 Eq0 Eq2. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent 1 w0).
Qed.
Theorem ex_issue_flush_equal {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc(7951%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc(8381%num)(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof. rewrite ex_wb_flush_equal. exact(Logic.eq_sym(proj2(PipelineFlushCoherence.PipelineFlushCoherence.pipeline_flush_equal choices phase previous inputs states view))). Qed.
Print Assumptions ex_issue_flush_equal.
Theorem surviving_capture_ex_flush_clear choices owner states tokens stores older inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle owner)older inputs states)
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices owner states tokens stores):
 EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens owner(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens) ->
 is_zero(Store.acc(7951%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 intro Present.
 have [last Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices owner states tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices owner states tokens stores History).
 have [Reset[Flush Rest]]:=EXIssueSurvivalWindow.EXIssueSurvivalWindow.fresh_present owner _ tokens last Order Present.
 rewrite ex_issue_flush_equal. exact Flush.
Qed.
Print Assumptions surviving_capture_ex_flush_clear.
End EXForwardFlushEquality.
