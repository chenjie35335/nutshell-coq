From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExpectedCursorLedger IMCFetchActivePendingHistory IMCFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMWeakPCFrontier IMCNoExceptionExecutionDomain.
From NutProof Require IMCPCJointInvariantDraft.
From NutProof Require IMCPCJointHeadInterface.
From NutProof Require IMCPCJointInvariantV2 IMCIdleOddAnchorSpan IMCRedirectCursorStep IMCPCJointSchema IMCWait2RequestAnchorSpan IMCExtraSixRequestFirstCF IMCNoExceptionActualPoint IMCIdleWaitingCursor.
From NutProof Require IMCPCConcreteCausalLedger.
From NutProof Require IMCPCGeneratedCausalLedger IMCPCForceBirthSound IMCPCWait2BirthSound IMCPCWait3PredictionCompatibility.
Module IMCPCGeneratedRouteSound.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.

Theorem physical_sound choices initial whole parent first expected cursor cause:
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.birth choices initial whole parent first expected cursor cause ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_compatibility cause ->low 39 expected=low 39 cursor.
Proof.
 move=>Domain Born. destruct Born as[parent first records Run Link Capture Shape NonBRU|
 parent first records Run Link Capture Shape|
 producer waitingfirst parent first producer_records records ProducerRun Enter Shape Span Run Link Capture State|
 parent first records Run Link Capture State];move=>Compatible.
 - unfold IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_pc. rewrite !(low_low _(leqnn 39)). symmetry. exact Compatible.
 - rewrite(low_low _(leqnn 39)).
   exact(IMCPCForceBirthSound.IMCPCForceBirthSound.actual_compatible choices initial whole parent records Run Capture Shape Compatible).
 - exact(IMCPCWait2BirthSound.IMCPCWait2BirthSound.actual_compatible choices initial whole producer waitingfirst parent records Enter Shape Span Run Capture State Compatible).
 - have Equal:=proj2(IMCPCWait3PredictionCompatibility.IMCPCWait3PredictionCompatibility.prediction_iff choices initial whole parent records Run Capture State)Compatible.
   by rewrite Equal.
Qed.
Theorem route_sound choices initial whole parent first expected cursor causes:
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.route choices initial whole parent first expected cursor causes ->
 (forall cause,List.In cause causes ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_compatibility cause) ->low 39 expected=low 39 cursor.
Proof.
 move=>Domain Route. induction Route as[value|expected cursor cause Born|records Run Link Capture NonBRU|expected middle cursor left right Left IHLeft Right IHRight];move=>Compatible.
 - reflexivity.
 - exact(physical_sound choices initial whole parent first expected cursor cause Domain Born(Compatible cause(or_introl Logic.eq_refl))).
 - have Equal:=Compatible _ (or_introl Logic.eq_refl).
   unfold IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_pc. rewrite !(low_low _(leqnn 39)). symmetry. exact Equal.
 - have L:low 39 expected=low 39 middle.
   { apply IHLeft. move=>cause Member. apply Compatible. apply List.in_or_app. by left. }
   have R:low 39 middle=low 39 cursor.
   { apply IHRight. move=>cause Member. apply Compatible. apply List.in_or_app. by right. }
   exact(Logic.eq_trans L R).
Qed.
End IMCPCGeneratedRouteSound.
