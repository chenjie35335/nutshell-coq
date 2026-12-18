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
From NutFixed Require Import RFPortStorage RFPortIMC RFPortJoint RFPortPaired DUTAdd64Cone.
From NutFixed Require Import RFPortJointBus RFPortJointCycle RFPortJointActive.
From NutFixed Require Import RFPortJointTicket RFPortJointWindow.
From NutFixed Require Import RFPortJointDispatch RFPortJointDestination RFPortJointSignatureOne RFPortJointSignatureWinner.
From NutFixed Require Import RFPortJointWBResolution RFPortJointSignaturePort RFPortJointDestinationISA.
From NutFixed Require Import CSRPortHistoryExtras RFPortJointWBChoice RFPortJointPCOrigin RFPortJointWBSource
 RFPortJointWBDispatch CSRPortDecoderFault RFPortCSRHistory.
From NutFixed Require Import RFPortJointRecognized RFPortJointRegisterTags RFPortJointRegisterKind
 RFPortJointRegisterHeld RFPortJointRegisterSlot RFPortJointRegisterAccess RFPortJointRegisterALU
 RFPortJointRegisterMDU RFPortJointRegister RFPortJointWide RFPortJointDivide.
From NutFixed Require Import RFPortJointMulTiming RFPortJointDivTiming RFPortJointMultiply RFPortJointRegisterProof.
Module RFJointMDUTiming.
Import RFJointRegisterKind LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes.
Lemma classes out: out \in outputs -> out \notin RFJointRegisterALU.standard ->
 (exists k,out=RFJointMultiply.output k) \/ (exists k,out=RFJointDivide.output k).
Proof.
 move=> H Not. have M:=LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ H.
 unfold outputs in M.
 case:M=> [Eq|M];first by subst out;right;exists (RFJointDivide.UnsignedWord RFJointDivide.UW.REMUW).
 case:M=> [Eq|M];first by subst out;right;exists (RFJointDivide.Word RFJointDivide.SW.REMW).
 case:M=> [Eq|M];first by subst out;right;exists (RFJointDivide.UnsignedWord RFJointDivide.UW.DIVUW).
 case:M=> [Eq|M];first by subst out;right;exists (RFJointDivide.Word RFJointDivide.SW.DIVW).
 case:M=> [Eq|M];first by subst out;left;exists (RFJointMultiply.More RFJointMultiply.M.MULW).
 case:M=> [Eq|M];first by subst out;right;exists (RFJointDivide.Unsigned RFJointDivide.U.REMU).
 case:M=> [Eq|M];first by subst out;right;exists (RFJointDivide.REM).
 case:M=> [Eq|M];first by subst out;right;exists (RFJointDivide.Unsigned RFJointDivide.U.DIVU).
 case:M=> [Eq|M];first by subst out;right;exists (RFJointDivide.DIV).
 case:M=> [Eq|M];first by subst out;left;exists (RFJointMultiply.MULHU).
 case:M=> [Eq|M];first by subst out;left;exists (RFJointMultiply.More RFJointMultiply.M.MULHSU).
 case:M=> [Eq|M];first by subst out;left;exists (RFJointMultiply.More RFJointMultiply.M.MULH).
 case:M=> [Eq|M];first by subst out;left;exists (RFJointMultiply.MUL).
 exfalso. move/negP:Not=> Not. apply Not.
 unfold RFJointRegisterALU.standard. cbn [List.In] in M. repeat (destruct M as [<-|M];first reflexivity). contradiction.
Qed.
Theorem actual (effects:RFJoint.rule) (Checked:RFJoint.proved effects) choices inputs result start xs rest states u w x older lane row:
 generated_lo_run choices inputs=Some result -> samples inputs=xs++rest ->
 Store.acc 75994%num x=[::true] ->
 RFJointCycle.all_before effects (w::x::older) ->
 ProtocolRun.initial_run choices inputs start ->
 logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u -> RFJointActive.fired x ->
 RFCommit.owner (x::older)=Some x ->
 RFJointRecognized.fronts u x older ->
 List.In lane lanes -> index lane=RFJointTicket.rd u (RFJointDestinationISA.format u) ->
 RFJointSignatureOne.writer u=Some row -> selected lane u=Some (row_data row) ->
 wrote (index lane) w=true -> row_data row \in outputs ->
 RFJointRegisterProof.needed (row_data row) u x older.
Proof.
 move=> Run Seq EX Earlier Init Log Valid Fire Own Front In Id Writer Sel Hit RR.
 unfold RFJointRegisterProof.needed. case N:(row_data row \in RFJointRegisterALU.standard);first done.
 have NZ:RFJointTicket.rd u (RFJointDestinationISA.format u)<>0
   by rewrite -Id;exact (RFJointTicket.nonzero lane In).
 unfold RFJointRecognized.fronts in Front. rewrite (introF eqP NZ) in Front.
 have [FU [ALU MDU]]:=RFJointRegisterSlot.decoded choices inputs start xs states u w x older row Init Log Valid Fire NZ Writer RR (proj2 Front).
 have Both:=RFJointRegisterAccess.actual choices inputs start xs states u w x older row lane Init Log Valid NZ Writer RR (proj2 Front) Hit.
 have [ [k K] | [k K] ]:=classes _ RR (negbT N).
 - rewrite K in FU,MDU |- *. have [_ [A B]]:=RFJointRegisterMDU.mult k.
   rewrite A in FU. rewrite B in MDU.
   exact (RFJointMulTiming.multiply choices inputs result start xs rest states u w x older k Run Init Seq Log EX Fire FU MDU).
 - rewrite K in FU,MDU |- *. have [_ [A B]]:=RFJointRegisterMDU.div k.
   rewrite A in FU. rewrite B in MDU.
   exact (RFJointDivTiming.divide _ Checked choices inputs result start xs rest states u w x older k
      Run Init Seq Log EX Fire FU MDU Earlier Both).
Qed.
Print Assumptions actual.
End RFJointMDUTiming.
