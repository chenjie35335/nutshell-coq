From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryCheckerIssueWord EXTokenHistoryValidity MemoryWidthEnableReferenceValid ReferenceMemoryInstructionActive.
Module MemoryWidthEnabledCheckerOrigin.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem memory_valid_checker_enabled :
 (is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false \/is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false) ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=> Valid. have NotEmpty:=ReferenceMemoryInstructionActive.ReferenceMemoryInstructionActive.memory_valid_not_empty view Valid.
 have Shape:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view.
 case Enabled:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 exfalso. apply NotEmpty. rewrite Shape Enabled.
 cbn[ReferenceMemoryInstructionActive.ReferenceMemoryInstructionActive.empty_words List.In];tauto.
Qed.
Lemma valid_checker_has_token tokens :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens ->
 (is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false \/is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false) ->
 exists owner,EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner.
Proof.
 move=> [_ [_ Checker]]Valid.
 have Enabled:=memory_valid_checker_enabled Valid.
 unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.active in Checker. rewrite Enabled in Checker.
 destruct(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens)as[owner|]eqn:Slot.
 - by exists owner.
 - discriminate Checker.
Qed.
Theorem write_enabled_recorded_checker k tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 LoFormalVerification.LoFormalVerification.expr_true choices phase [::](LoFormalExpr.LoFormalExpr.PropertyEnable 78)lo_module_0_ports lo_module_0_stmts lo_assert_78_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 exists owner issue,EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner /\ stores owner=Some issue /\
 Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=low 32(Store.acc 8378%num issue).
Proof.
 move=> History Enabled.
 have Valid:=MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.write_enable_valid view Enabled.
 have Slots:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens
 (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k states tokens stores History)(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have [owner Slot]:=valid_checker_has_token tokens Slots(or_introl Valid).
 have [issue [At Word]]:=EXMemoryCheckerIssueWord.EXMemoryCheckerIssueWord.actual_checker_issue_word choices k states tokens stores(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)owner History(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)Slot.
 exists owner,issue. exact(conj Slot(conj At Word)).
Qed.
Theorem read_enabled_recorded_checker k tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 LoFormalVerification.LoFormalVerification.expr_true choices phase [::](LoFormalExpr.LoFormalExpr.PropertyEnable 81)lo_module_0_ports lo_module_0_stmts lo_assert_81_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 exists owner issue,EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner /\ stores owner=Some issue /\
 Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=low 32(Store.acc 8378%num issue).
Proof.
 move=> History Enabled.
 have Valid:=MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.read_enable_valid view Enabled.
 have Slots:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens
 (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k states tokens stores History)(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have [owner Slot]:=valid_checker_has_token tokens Slots(or_intror Valid).
 have [issue [At Word]]:=EXMemoryCheckerIssueWord.EXMemoryCheckerIssueWord.actual_checker_issue_word choices k states tokens stores(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)owner History(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)Slot.
 exists owner,issue. exact(conj Slot(conj At Word)).
Qed.
End Actual.
Print Assumptions memory_valid_checker_enabled.
Print Assumptions write_enabled_recorded_checker.
Print Assumptions read_enabled_recorded_checker.
End MemoryWidthEnabledCheckerOrigin.
