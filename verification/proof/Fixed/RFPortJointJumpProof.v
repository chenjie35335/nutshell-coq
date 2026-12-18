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
From NutFixed Require Import RFPortJointRecognized RFPortJointJumpKind RFPortJointJumpTags RFPortJointJumpSlot RFPortJointJumpLink
 RFPortLink RFPortJointJumpOutput CSRPortPCResolved CSRPortPCResolvedViews.
Module RFJointJumpProof.
Import RFJointJumpKind.
Definition kind (out:VarOrder.T):=if out==56232%num then RFLink.ShortB else if out==65185%num then RFLink.JALR else RFLink.JAL.
Lemma lookup out:List.In out outputs ->
 RFLink.output (kind out)=out /\ RFLink.wide (kind out)=wide out /\ RFJointJumpTags.fu out=0.
Proof. unfold outputs. move=> [<-|[<-|[<-|[]]]];repeat split. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Theorem actual choices inputs start xs states u w x older lane row :
 ProtocolRun.initial_run choices inputs start ->
 logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u -> RFJointActive.fired x ->
 RFCommit.owner (x::older)=Some x ->
 RFJointRecognized.fronts u x older ->
 List.In lane lanes -> index lane=RFJointTicket.rd u (RFJointDestinationISA.format u) ->
 RFJointSignatureOne.writer u=Some row -> selected lane u=Some (row_data row) ->
 wrote (index lane) w=true -> row_data row \in outputs ->
 CSRPortPCResolved.CSRPortPCResolved.ordered (w::x::older) ->
 RFJointJumpOutput.accepts lane u w (x::older).
Proof.
 move=> Init Log Valid Fire Own Front In Id Writer Sel Hit RR Seq.
 have NZ:RFJointTicket.rd u (RFJointDestinationISA.format u)<>0
   by rewrite -Id;exact (RFJointTicket.nonzero lane In).
 unfold RFJointRecognized.fronts in Front. rewrite (introF eqP NZ) in Front.
 have [FU [Width [n [Bit Code]]]]:=RFJointJumpSlot.decoded choices inputs start xs states u w x older row Init Log Valid Fire NZ Writer RR (proj2 Front).
 have [Out [Len Unit]]:=lookup _ (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ RR).
 rewrite Unit in FU.
 have [Arch _]:=CSRPortPCResolvedViews.CSRPortPCResolvedViews.aligned _ _ _ _ _ _ _ Log Seq.
 have [p [prev [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [p1 [prev1 [i1 [wv [AtX [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [p2 [prev2 [i2 [xv [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ AtX.
 rewrite U in Valid.
 have EX:=CSRPortPCResolvedViews.CSRPortPCResolvedViews.back xv wv uv Valid.
 rewrite -W -X in EX.
 have Output:selected lane u=Some (RFLink.output (kind (row_data row))) by rewrite Out.
 apply (RFPaired.commit RFJointJumpOutput.output RFJointJumpOutput.tag RFJointJumpOutput.operands _ _ _ _
    (kind (row_data row),exist _ n Bit) x Output Hit Own FU Code).
 split.
 - change (Store.acc 19147%num u=RFLinkPC.pc_sign_extension39 (Store.acc 76112%num x)).
   by rewrite Arch /CSRPortPCResolved.CSRPortPCResolved.head EX.
 - change (Store.acc 80960%num x=[::RFLink.wide (kind (row_data row))]). by rewrite Len.
Qed.
Print Assumptions actual.
End RFJointJumpProof.
