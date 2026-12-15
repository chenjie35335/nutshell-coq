From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendIMCLegalInstructionDomain FrontendWordOwnerSourcePrefix EXFunctionExecutionPrefixes EXFunctionHistory EXFunctionHistoryRaw EXFunctionJointHistory EXTokenHistoryValidity EXFunctionPacketOrigin CheckerIssueStoreOrigin ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module FrontendIMCLegalOwnerExecution.
Definition recorded_imc(stores:nat->option Store.t):Prop:=
 forall owner issue,stores owner=Some issue ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 8378%num issue).
Theorem recorded_from_frontend choices reset_sample initial whole k states tokens stores:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.sources_reached choices initial whole stores ->recorded_imc stores.
Proof.
 move=>Init Domain History Sources owner issue At.
 have[id[source[Earlier[Capture[Reached Word]]]]]:=FrontendWordOwnerSourcePrefix.FrontendWordOwnerSourcePrefix.recorded_owner_word_same_prefix choices reset_sample initial whole k states tokens stores owner issue Init History Sources At.
 have Allowed:=FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.captured_imc choices initial whole id source Domain Reached Capture.
 rewrite Word. exact(proj2(FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word_fit64 _)Allowed).
Qed.
Lemma imc_checker_word word:
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.checker_word word)<->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word word.
Proof.
 unfold EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.checker_word.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -(@low_as_extract 32 _ Logic.eq_refl)
 !(low_low _ (leqnn 32))(low_low _ (Logic.eq_refl true:32<=64)).
 exact(FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word_low32 word).
Qed.
Theorem ex_owner_imc choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner:
 recorded_imc stores ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Recorded Slot.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices k states tokens stores History owner Slot.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[EX _]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Word:=EX owner Slot. rewrite(Projection owner)At in Word. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Word.
 rewrite Word. exact(proj2(FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word_fit64 _)(Recorded owner issue At)).
Qed.
Theorem checker_owner_imc choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner:
 recorded_imc stores ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Recorded Slot.
 have[issue At]:=CheckerIssueStoreOrigin.CheckerIssueStoreOrigin.checker_has_recorded_issue_store choices k states tokens stores History owner Slot.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[_[_ Checker]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Word:=Checker owner Slot. rewrite(Projection owner)At in Word. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Word.
 rewrite Word. exact(proj2(imc_checker_word _)(Recorded owner issue At)).
Qed.
Theorem all_valid_imc choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 recorded_imc stores ->
 (is_zero(Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) /\
 (is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Recorded.
 have[EX[_ Checker]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens
 (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k states tokens stores History)_(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 split.
 - move=>Valid. rewrite /EXWBCheckerTokenStep.EXWBCheckerTokenStep.active Valid in EX.
   case Slot:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens)=>[owner|]in EX;last discriminate EX.
   exact(ex_owner_imc choices k states tokens stores History view owner Recorded Slot).
 - move=>Valid. rewrite /EXWBCheckerTokenStep.EXWBCheckerTokenStep.active Valid in Checker.
   case Slot:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens)=>[owner|]in Checker;last discriminate Checker.
   exact(checker_owner_imc choices k states tokens stores History view owner Recorded Slot).
Qed.
Print Assumptions all_valid_imc.
End FrontendIMCLegalOwnerExecution.
