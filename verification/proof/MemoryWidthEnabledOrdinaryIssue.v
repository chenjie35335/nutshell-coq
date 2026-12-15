From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMemorySelectedRowResult MemoryWidthEnabledCheckerOrigin MemoryProofSupportLayers.
Module MemoryWidthEnabledOrdinaryIssue.
Lemma ordinary_low32 word:
 MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(low 32 word) ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word word.
Proof.
 move=> [d [Member Match]]. exists d. split;first exact Member.
 rewrite low_low in Match;last exact Logic.eq_refl. exact Match.
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem write_enabled_ordinary_issue k tokens stores:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 LoFormalVerification.LoFormalVerification.expr_true choices phase [::](LoFormalExpr.LoFormalExpr.PropertyEnable 78)lo_module_0_ports lo_module_0_stmts lo_assert_78_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 exists owner issue,EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner /\ stores owner=Some issue /\
 MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 8378%num issue).
Proof.
 move=> History Enabled.
 have [owner [issue [Slot [At Word]]]]:=MemoryWidthEnabledCheckerOrigin.MemoryWidthEnabledCheckerOrigin.write_enabled_recorded_checker view k tokens stores History Enabled.
 have Valid:=MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.write_enable_valid view Enabled.
 have Ordinary:=ReferenceMemorySelectedRowResult.ReferenceMemorySelectedRowResult.memory_valid_raw_ordinary view(or_introl Valid).
 rewrite Word in Ordinary. exists owner,issue. exact(conj Slot(conj At(ordinary_low32 _ Ordinary))).
Qed.
Theorem read_enabled_ordinary_issue k tokens stores:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 LoFormalVerification.LoFormalVerification.expr_true choices phase [::](LoFormalExpr.LoFormalExpr.PropertyEnable 81)lo_module_0_ports lo_module_0_stmts lo_assert_81_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 exists owner issue,EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner /\ stores owner=Some issue /\
 MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 8378%num issue).
Proof.
 move=> History Enabled.
 have [owner [issue [Slot [At Word]]]]:=MemoryWidthEnabledCheckerOrigin.MemoryWidthEnabledCheckerOrigin.read_enabled_recorded_checker view k tokens stores History Enabled.
 have Valid:=MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.read_enable_valid view Enabled.
 have Ordinary:=ReferenceMemorySelectedRowResult.ReferenceMemorySelectedRowResult.memory_valid_raw_ordinary view(or_intror Valid).
 rewrite Word in Ordinary. exists owner,issue. exact(conj Slot(conj At(ordinary_low32 _ Ordinary))).
Qed.
End Actual.
Print Assumptions write_enabled_ordinary_issue.
Print Assumptions read_enabled_ordinary_issue.
End MemoryWidthEnabledOrdinaryIssue.
