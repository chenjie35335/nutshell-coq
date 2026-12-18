From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortStorage RFPortCSRHistory CSRPortHistoryExtras.
From NutFixed Require PCPortQueue RFPortJointWBQueueRead RFPortJointWBQueuePush RFPortJointWBQueueStep.
From NutFixed Require Import RFPortJointPCOrigin RFPortJointWBResult RFPortJointTicket RFPortJointDestinationISA
 CSRPortThreeView EventPortSignals CSRPortQueueRead CSRPortDecoderPaths.
From NutFixed Require Import RFPortJointWBSource RFPortJointSignatureOne RFPortJointWBNonzero RFPortJointDestination.
From NutFixed Require Import RFPortJointZeroFetch RFPortJointSignatureMask RFPortJointSignature
 RFPortJointDestinationCode RFPortJointKindInverse RFPortJointKindClass RFPortJointField.
From NutProof Require Import DecoderMaskProjection.
Module RFJointGuardLink.
Import RFJointWBSource RFJointSignatureOne RFJointSignature.
Definition link r k :=
 (cmp k==gate k) &&
 (RFJointSignatureMask.padded (literal k)==low 32 (RFJointKindClass.literal r)) &&
 (RFJointSignatureMask.padded (pattern_bits k)==low 32 (RFJointKindClass.query r)).
Definition full r := (extract 1 0 (RFJointKindClass.query r)==ones 2) &&
 (extract 1 0 (RFJointKindClass.literal r)==ones 2).
Lemma visible word r k:
 RFJointKindInverse.matched word r ->
 link r k ->
 RFJointSignatureMask.pattern k (low 32 word)=true.
Proof.
 move=> Match /andP[/andP[_ /eqP A] /eqP B].
 change (RFJointKindClass.literal r=low 64 (andB word (RFJointKindClass.query r))) in Match.
 rewrite /RFJointSignatureMask.pattern A B Match (low_low _ (Logic.eq_refl true:32<=64)).
 by rewrite -DecoderMaskProjection.DecoderMaskProjection.low_andB (low_low _ (leqnn 32)) eqxx.
Qed.
Lemma long word r :
 RFJointKindInverse.matched word r -> full r -> extract 1 0 word=[::true;true].
Proof.
 move=> Match /andP[/eqP Low /eqP Tag].
 exact (Logic.eq_trans (DecoderMaskExtract.fitted_masked_match_field 1 0 64 word
   (RFJointKindClass.query r) (RFJointKindClass.literal r) Logic.eq_refl Low Match) Tag).
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module writes.
Lemma hit {choices phase states st te} (snap:S.snapshot choices phase states st te) word r k :
 List.In k columns -> RFJointKindInverse.matched word r -> link r k ->
 Store.acc 19145%num (C.current_values st)=low 32 word ->
 is_zero (Store.acc (gate k) (C.current_values st))=false.
Proof.
 move=> K M H Eq. have /andP[/andP[/eqP E _] _]:=H.
 by rewrite -E (RFJointSignatureMask.compare snap k K) Eq (visible _ _ _ M H).
Qed.
Theorem matching choices initial xs states u w x past issue f pkt n src:
 logged choices initial xs states (u::w::x::past) ->
 is_zero (Store.acc 11610%num u)=false ->
 is_zero (Store.acc 75730%num u)=false ->
 RFJointPCOrigin.packet past issue f pkt n src ->
 Store.acc 19145%num u=low 32 (Store.acc 83858%num pkt).
Proof.
 move=> Log Live Fetch [Sel [Push [Pos _]]].
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev [k [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 subst u w x.
 
 have Commit:=RFJointZeroFetchSource.committed v wv uv Live Fetch.
 have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices initial _ _
  (RFCSRInstruction.issued _ _ _ _ Push) _ _ Old. subst pkt.
 have Inst:=RFLoadDispatch.fields _ _ _ _ _ _ _ Sel Push Pos _ _ Old CSRPortQueueRead.CSRPortQueueRead.Instruction.
 rewrite (CSRPortDecoderPaths.CSRPortDecoderPaths.word_value snap true) in Inst.
 change (Store.acc 8978%num issue=C.fit (Fuint 64) (Store.acc 83858%num (C.current_values st))) in Inst.
 have [EX _]:=IssuePorts.ports _ _ _ _ _ _ _ _ _ v Old Sel.
 by rewrite Commit EX /IssuePorts.inst Inst T.fit_idempotent shrink.
Qed.
Print Assumptions matching.
End RFJointGuardLink.
