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
From NutFixed Require PCPortQueue RFPortForwardQueueRead RFPortForwardQueuePush RFPortForwardQueueStep.
From NutFixed Require Import RFPortJointPCDual PCPortRegisters CSRPortQueuePush.
From NutFixed Require Import RFPortJointPCFetch CSRPortFrontendRoute FrontendPCTransport.
From NutFixed Require Import RFPortJointPCLineage RFPortJointPCFields RFPortJointPCEX RFPortJointPCControls
 RFPortJointPCIssue CSRPortLoggedIssue CSRPortDecoderPaths CSRPortQueueRead.
Module RFJointPCOrigin.
Import RFJointPCFetch.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Definition packet past issue f pkt n source :=
 RFCSRIssue.issued past=Some issue /\ RFCSRPush.issued f past=Some (pkt,true) /\
 Store.acc 312%num issue=PCPortQueue.PCPortQueue.index f /\
 exists pre post, past=post++pkt::pre /\ walk pre=Some(n,source).
Theorem actual choices init initial xs states x past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial ->
 logged choices initial xs states (x::past) ->
 Store.acc 8408%num x<>zeros 64 ->
 exists issue f pkt n source,
 packet past issue f pkt n source /\
 Store.acc 7676%num x=C.fit (Fuint 39) (Store.acc 86767%num source) /\
 Store.acc 76035%num x=C.fit (Fuint 64) (Store.acc 82681%num source) /\
 Store.acc 8977%num issue=C.fit (Fuint 39) (Store.acc 86767%num source) /\
 (Store.acc 8503%num issue=[::true] -> RFJointPCIssue.controls issue).
Proof.
 move=> Init Log NZ.
 have [prefix [prev [i [w [Tail [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log. subst x.
 have [_ [issue [_ [f [pkt [p [_ [Sel [Push Pos]]]]]]]]]:=
    CSRPortLoggedIssue.CSRPortLoggedIssue.origin _ _ _ _ _ _ Init Tail _ _ _ w NZ.
 have [Port [pre [post [n [source [Eq [At [PC Word]]]]]]]]:=
    RFJointPCLineage.issued _ _ _ Init _ _ _ _ Push _ _ Tail. subst p.
 have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices initial _ _
  (RFCSRInstruction.issued _ _ _ _ Push) _ _ Tail. subst pkt.
 have Fields:=RFJointPCFields.fields _ _ _ _ _ _ _ Sel Push Pos _ _ Tail.
 have Inst:=RFLoadDispatch.fields _ _ _ _ _ _ _ Sel Push Pos _ _ Tail CSRPortQueueRead.CSRPortQueueRead.Instruction.
 rewrite PC in Fields.
 rewrite (CSRPortDecoderPaths.CSRPortDecoderPaths.word_value snap true) in Inst.
 change (Store.acc 8978%num issue=C.fit (Fuint 64) (Store.acc 83858%num (C.current_values st))) in Inst.
 rewrite (CSRPortFrontendRoute.CSRPortFrontendRoute.route snap) Word
    !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Inst.
 have [EX _]:=IssuePorts.ports _ _ _ _ _ _ _ _ _ w Tail Sel.
 exists issue,f,(C.current_values st),n,source. split.
 - split;first exact Sel. split;first exact Push. split;first exact Pos.
   exists pre,post. by split.
 split.
 - by rewrite (RFJointPCEX.history _ _ _ _ Sel _ _ _ _ _ w Tail) Fields
    ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 split.
 - by rewrite EX /IssuePorts.inst Inst ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 split;first exact Fields.
 exact (RFJointPCControls.controls _ _ _ _ _ _ _ _ Init Log NZ Sel).
Qed.
Print Assumptions actual.
End RFJointPCOrigin.
