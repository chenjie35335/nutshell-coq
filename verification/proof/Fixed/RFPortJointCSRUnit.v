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
From NutFixed Require Import RFPortJointLoadFU RFPortJointLoadPattern RFPortJointWBSource RFPortLoadReference
 CSRPortIssueRegisters CSRPortDecoderFault RFPortLoadHistoryControl RFPortJointActive.
From NutFixed Require Import RFPortJointLoadSlot RFPortJointReadRows RFPortJointReadMask
 RFPortJointWBMatch RFPortLoadHistoryPattern RFPortJointGuardLink RFPortJointSignatureOne.
From NutFixed Require Import FixedCSRSelect FixedCSRCommon CSRPortDecoderOverride CSRPortPattern CSRPortOpcode CSRPortDecode CSRPortOwnerFlow.
Module RFJointCSRUnit.
Import RFJointLoadSlot.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Definition form (f:FixedCSRCommon.FixedCSRCommon.form) :=
 match f with
 |FixedCSRCommon.FixedCSRCommon.RW=>CSRPortOpcode.CSRPortOpcode.RW
 |FixedCSRCommon.FixedCSRCommon.RS=>CSRPortOpcode.CSRPortOpcode.RS
 |FixedCSRCommon.FixedCSRCommon.RC=>CSRPortOpcode.CSRPortOpcode.RC
 |FixedCSRCommon.FixedCSRCommon.RWI=>CSRPortOpcode.CSRPortOpcode.RWI
 |FixedCSRCommon.FixedCSRCommon.RSI=>CSRPortOpcode.CSRPortOpcode.RSI
 |FixedCSRCommon.FixedCSRCommon.RCI=>CSRPortOpcode.CSRPortOpcode.RCI
 end.
Lemma word {choices phase states st te} (snap:S.snapshot choices phase states st te) op b:
 let s:=C.current_values st in
 is_zero (Store.acc (FixedCSRSelect.FixedCSRSelect.op op) s)=false ->
 Store.acc 19145%num s=low 32 b -> CSRPortOpcode.CSRPortOpcode.pattern (form op) b.
Proof.
 move=> s Gate Word. rewrite (FixedCSRSelect.FixedCSRSelect.actual snap op) in Gate.
 have Match:FixedCSRSelect.FixedCSRSelect.active s op=true.
 { by case E:(FixedCSRSelect.FixedCSRSelect.active s op) in Gate |- *. }
 have H:=Logic.eq_sym (eqP Match).
 apply CSRPortPattern.CSRPortPattern.lift.
 unfold CSRPortOpcode.CSRPortOpcode.instruction.
 rewrite CSRPortOwnerFlow.CSRPortOwnerFlow.bottom
   !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (leqnn 32))
   (low_low _ (Logic.eq_refl true : 32<=64)) -Word.
 have Eq:CSRPortOpcode.CSRPortOpcode.literal32 (form op)=FixedCSRSelect.FixedCSRSelect.literal32 op by destruct op.
 rewrite Eq. exact H.
Qed.
Theorem unit choices start xs states u w x past issue f pkt n src op:
 logged choices start xs states (u::w::x::past) ->
 RFJointActive.valid u -> is_zero (Store.acc 75730%num u)=false ->
 RFJointPCOrigin.packet past issue f pkt n src ->
 is_zero (Store.acc (FixedCSRSelect.FixedCSRSelect.op op) u)=false ->
 Store.acc 8367%num x=from_nat 3 3.
Proof.
 move=> Log Live Fetch Origin Gate.
 have Eq:=RFJointGuardLink.matching _ _ _ _ _ _ _ _ _ _ _ _ _ Log Live Fetch Origin.
 have [Issued [Push [Pos _]]]:=Origin.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev [k [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
   (RFCSRInstruction.issued _ _ _ _ Push) _ _ Old.
 subst pkt u x.
 have Pattern:=word (RFStorage.snapshot uv) op _ Gate Eq.
 have [Unit Func]:=CSRPortDecoderOverride.CSRPortDecoderOverride.overrides snap true (form op) Pattern.
 have Fields:=RFLoadDispatch.fields _ _ _ _ _ _ _ Issued Push Pos _ _ Old.
 have IE:=RFCSRIssue.history choices start _ _ Issued _ _ _ _ _ v Old.
 have A:Store.acc 8367%num (lane_store v)=C.fit (Fuint 3) (Store.acc (CSRPortQueueRead.CSRPortQueueRead.output CSRPortQueueRead.CSRPortQueueRead.FunctionalUnit) issue):=IE CSRPortIssueRegisters.CSRPortIssueRegisters.Unit.
 by rewrite A (Fields CSRPortQueueRead.CSRPortQueueRead.FunctionalUnit) Unit.
Qed.
Print Assumptions unit.
End RFJointCSRUnit.
