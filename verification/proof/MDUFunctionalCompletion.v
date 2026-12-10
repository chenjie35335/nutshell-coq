From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MscratchWriteFuSignal MscratchCompletionBindings ScoreboardWBWriterOriginBindings DUTIssueCaptureProgress DUTIssueControlContract DUTIssueControlTypes RFWriteCone LoExpressionFacts ParameterizedRFTransitionCone.
Module MDUFunctionalCompletion.
(* Actual FU2 completion follows the multi-cycle MDU output valid; no fixed-latency or no-stall premise. *)
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac cmp_member := apply MscratchCompletionBindings.MscratchCompletionBindings.pending;
 cbn [MscratchCompletionBindings.MscratchCompletionBindings.statements List.In]; tauto.
Ltac completion_member := apply ScoreboardWBWriterOriginBindings.ScoreboardWBWriterOriginBindings.control_equation_pending;
 cbn [ScoreboardWBWriterOriginBindings.ScoreboardWBWriterOriginBindings.control_equation_statements List.In]; tauto.
Ltac input_member := apply DUTIssueCaptureProgress.ICP.member_pending;
 cbn [DUTIssueCaptureProgress.ICP.statements List.In]; tauto.
Ltac input_type := apply DUTIssueCaptureProgress.ICP.wire_type;
 cbn [DUTIssueCaptureProgress.ICP.wires List.In]; tauto.
Theorem mdu_completion_boolean {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) (completed:bool) :
 Store.acc (7967%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =from_nat 3 2 ->
 Store.acc (8009%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true] ->
 Store.acc 41740%num (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::completed] ->
 Store.acc (8256%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::completed].
Proof.
 move=> FU LiveTrue Out.
 have TFU:=DUTIssueControlContract.DUTIssueControlContract.issue_type view (7967%num) 3
 ltac:(cbn [DUTIssueControlTypes.dut_issue_control_type_frontier List.In]; tauto).
 have [MDU LSU]:=ScoreboardWBWriterOriginBindings.ScoreboardWBWriterOriginBindings.completion_wire_type view.
 have [T41753 E41753]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (41753%num) _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41753%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [::true]) (@Eref VarOrder.T (7967%num))) ltac:(cmp_member)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E41753.
 cbn [LoFirrtl.type_of_fexpr] in E41753. rewrite TFU FU in E41753.
 change (Store.acc (41753%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false]) in E41753.
 have [T41752 E41752]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (41752%num) _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41752%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [::false;true]) (@Eref VarOrder.T (7967%num))) ltac:(cmp_member)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E41752.
 cbn [LoFirrtl.type_of_fexpr] in E41752. rewrite TFU FU in E41752.
 change (Store.acc (41752%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true]) in E41752.
 have [T51 E51]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (41751%num) _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41751%num) (@Emux VarOrder.T (@Eref VarOrder.T (41753%num)) (@Eref VarOrder.T (41741%num)) (@Econst VarOrder.T (Fuint 1) [::true])) ltac:(completion_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T51. rewrite LSU in T51.
 change (TE.vtyp (41751%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T51.
 rewrite RFWriteCone.RFWriteCone.value_mux in E51.
 cbn [LoFirrtl.type_of_fexpr] in E51. rewrite LSU !RFWriteCone.RFWriteCone.value_ref E41753 in E51.
 change (Store.acc (41751%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true]) in E51.
 have [T50 E50]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (41750%num) _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41750%num) (@Emux VarOrder.T (@Eref VarOrder.T (41752%num)) (@Eref VarOrder.T (41740%num)) (@Eref VarOrder.T (41751%num))) ltac:(completion_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T50. rewrite MDU T51 in T50.
 change (TE.vtyp (41750%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T50.
 rewrite RFWriteCone.RFWriteCone.value_mux in E50.
 cbn [LoFirrtl.type_of_fexpr] in E50. rewrite MDU T51 !RFWriteCone.RFWriteCone.value_ref E41752 Out in E50.
 change (Store.acc (41750%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::completed]) in E50.
 have EXType:TE.vtyp (8009%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by input_type.
 have OutputType:TE.vtyp (8318%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by input_type.
 have ReadyType:TE.vtyp (7952%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by input_type.
 have [_ EValid]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (41702%num) _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41702%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (8009%num)) (@Eref VarOrder.T (41750%num))) ltac:(completion_member)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in EValid.
 cbn [LoFirrtl.type_of_fexpr] in EValid. rewrite EXType T50 LiveTrue E50 in EValid.
 have EV:Store.acc (41702%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::completed].
 { rewrite EValid. by destruct completed. }
 have Output:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8318%num) (41702%num) 1 ltac:(input_member) OutputType.
 have [word [ReadyValue Ready]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (7952%num) (@Econst VarOrder.T (Fuint 1) [::true]) ltac:(input_member).
 change (Some [::true]=Some word) in ReadyValue. have Equal:=Some_inj ReadyValue. rewrite -Equal ReadyType in Ready.
 change (Store.acc (7952%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true]) in Ready.
 have [_ Capture]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (8256%num) _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8256%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (8318%num)) (@Eref VarOrder.T (7952%num))) ltac:(input_member)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Capture.
 cbn [LoFirrtl.type_of_fexpr] in Capture. rewrite OutputType ReadyType Output EV Ready in Capture.
 rewrite Capture. by destruct completed.
Qed.
Print Assumptions mdu_completion_boolean.
End MDUFunctionalCompletion.
