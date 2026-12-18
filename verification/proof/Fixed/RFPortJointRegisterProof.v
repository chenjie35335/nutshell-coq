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
Module RFJointRegisterProof.
Import RFJointRegisterKind.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Definition needed out u x older:=
 if out \in RFJointRegisterALU.standard then True else RFJointRegisterMDU.timing out u x older.
Theorem actual choices inputs start xs states u w x older lane row :
 ProtocolRun.initial_run choices inputs start ->
 logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u -> RFJointActive.fired x ->
 RFCommit.owner (x::older)=Some x ->
 RFJointRecognized.fronts u x older ->
 List.In lane lanes -> index lane=RFJointTicket.rd u (RFJointDestinationISA.format u) ->
 RFJointSignatureOne.writer u=Some row -> selected lane u=Some (row_data row) ->
 wrote (index lane) w=true -> row_data row \in outputs ->
 needed (row_data row) u x older ->
 RFJointDivide.combined lane u w (x::older) \/ RFJointWide.accepts lane u w (x::older).
Proof.
 move=> Init Log Valid Fire Own Front In Id Writer Sel Hit RR Time.
 have NZ:RFJointTicket.rd u (RFJointDestinationISA.format u)<>0
   by rewrite -Id;exact (RFJointTicket.nonzero lane In).
 unfold RFJointRecognized.fronts in Front. rewrite (introF eqP NZ) in Front.
 have [FU [ALU MDU]]:=RFJointRegisterSlot.decoded choices inputs start xs states u w x older row Init Log Valid Fire NZ Writer RR (proj2 Front).
 have Both:=RFJointRegisterAccess.actual choices inputs start xs states u w x older row lane Init Log Valid NZ Writer RR (proj2 Front) Hit.
 unfold needed in Time. case R:(row_data row \in RFJointRegisterALU.standard) in Time.
 - have Pair:=Both [::] x older Logic.eq_refl (List.Forall_nil _).
   have [Main|Wide]:=RFJointRegisterALU.accepts _ _ _ _ _ _ (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ R) Sel Hit Own FU ALU Pair.
   + by left;left;left.
   + by right.
 - have [p [prev [i [uv [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   have [q [s0 [j [wv [Mid _]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
   have Held:=fun newer launch tail=>RFJointRegisterHeld.launch choices start x newer launch tail _ _ _ Mid.
   left. exact (RFJointRegisterMDU.verified lane u w x older Own Hit Both Held _ Time Sel FU MDU).
Qed.
Print Assumptions actual.
End RFJointRegisterProof.
