From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendIMInstructionDomain FrontendWordOwnerSourcePrefix ReferenceFrontendIMCSRChoice EXFunctionExecutionPrefixes EXFunctionHistory EXFunctionHistoryRaw EXFunctionJointHistory EXTokenHistoryValidity EXFunctionPacketOrigin CheckerIssueStoreOrigin ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module FrontendIMOwnerExecution.











Definition recorded_im(stores:nat->option Store.t):Prop:=
 forall owner issue,stores owner=Some issue ->NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 8378%num issue).
Theorem recorded_from_frontend choices reset_sample initial whole k states tokens stores:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 NutProof.EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.sources_reached choices initial whole stores ->recorded_im stores.
Proof.
 move=>Init Domain History Sources owner issue At.
 have[id[source[Earlier[Capture[Reached Word]]]]]:=NutProof.FrontendWordOwnerSourcePrefix.FrontendWordOwnerSourcePrefix.recorded_owner_word_same_prefix choices reset_sample initial whole k states tokens stores owner issue Init History Sources At.
 have Allowed:=NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.captured_im choices initial whole id source Domain Reached Capture.
 rewrite Word. exact(proj2(NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word_fit64 _)Allowed).
Qed.
Lemma im_checker_word word:
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.checker_word word)<->NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word word.
Proof.
 unfold EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.checker_word.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -(@low_as_extract 32 _ Logic.eq_refl)
 !(low_low _ (leqnn 32))(low_low _ (Logic.eq_refl true:32<=64)).
 exact(NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word_low32 word).
Qed.
Theorem ex_owner_im choices k states tokens stores
 (History:NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner:
 recorded_im stores ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 7678%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Recorded Slot.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices k states tokens stores History owner Slot.
 have[words[Words Projection]]:=NutProof.EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[EX _]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Word:=EX owner Slot. rewrite(Projection owner)At in Word. cbn[NutProof.EXFunctionHistory.EXFunctionHistory.field_value]in Word.
 rewrite Word. exact(proj2(NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word_fit64 _)(Recorded owner issue At)).
Qed.
Theorem checker_owner_im choices k states tokens stores
 (History:NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner:
 recorded_im stores ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Recorded Slot.
 have[issue At]:=CheckerIssueStoreOrigin.CheckerIssueStoreOrigin.checker_has_recorded_issue_store choices k states tokens stores History owner Slot.
 have[words[Words Projection]]:=NutProof.EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[_[_ Checker]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Word:=Checker owner Slot. rewrite(Projection owner)At in Word. cbn[NutProof.EXFunctionHistory.EXFunctionHistory.field_value]in Word.
 rewrite Word. exact(proj2(im_checker_word _)(Recorded owner issue At)).
Qed.
Theorem all_valid_im choices k states tokens stores
 (History:NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 recorded_im stores ->
 (is_zero(Store.acc 8009%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 7678%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) /\
 (is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Recorded.
 have[EX[_ Checker]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens
 (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k states tokens stores History)_(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 split.
 - move=>Valid. rewrite /NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.active Valid in EX.
   case Slot:(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens)=>[owner|]in EX;last discriminate EX.
   exact(ex_owner_im choices k states tokens stores History view owner Recorded Slot).
 - move=>Valid. rewrite /NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.active Valid in Checker.
   case Slot:(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens)=>[owner|]in Checker;last discriminate Checker.
   exact(checker_owner_im choices k states tokens stores History view owner Recorded Slot).
Qed.
(* Full actual run entry: owner history and all source-prefix membership are
   constructed internally. No retired-only ISA scope, caller owner witness,
   source equality, noCSR write condition or prebuilt history is required. *)
Theorem execute_im choices reset_sample initial sample samples final:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial(sample::samples) ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some final ->
 exists k tokens stores,NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices k final tokens stores /\
 forall phase previous current_inputs(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous current_inputs final),
 (is_zero(Store.acc 8009%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 7678%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) /\
 MisaReferenceActualChoice.MisaReferenceActualChoice.choice_10205(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=None.
Proof.
 move=>Init Domain Run.
 have[k[tokens[stores[History Sources]]]]:=NutProof.EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.execute_nonempty choices reset_sample initial sample samples final Init Run.
 have Recorded:=recorded_from_frontend choices reset_sample initial(sample::samples)k final tokens stores Init Domain History Sources.
 exists k,tokens,stores. split;first exact History.
 move=>phase previous current_inputs view.
 have[EX Checker]:=all_valid_im choices k final tokens stores History view Recorded.
 split;first exact EX.
 exact(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.actual_no_choice view Checker).
Qed.
Print Assumptions execute_im.
End FrontendIMOwnerExecution.
