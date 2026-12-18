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
From NutFixed Require Import RFPortCSRFormat RFPortForwardDecode RFPortForwardQueueFields RFPortJointPCPacket RFPortJointPCFlags RFPortJointPCIssue CSRPortLoggedIssue.
Module RFJointPCControls.
Import RFPortForwardQueueRead.RFPortForwardQueueRead RFPortForwardQueuePush.RFPortForwardQueuePush.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Lemma member issue past:RFCSRIssue.issued past=Some issue -> List.In issue past.
Proof.
 induction past as [|s ss IH];first discriminate.
 cbn [RFCSRIssue.issued]. case:(is_zero _).
 - move=> H. right. exact (IH H).
 - move=> H. left. exact (Some_inj H).
Qed.
Theorem controls choices init start xs final x past issue :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (x::past) ->
 RFCSRIssue.L.held RFCSRIssue.G.Inst x<>zeros 64 ->
 RFCSRIssue.issued past=Some issue -> Store.acc 8503%num issue=[::true] ->
 RFJointPCIssue.controls issue.
Proof.
 move=> Init Log NZ Issued PC.
 have [pre [prev [i [v [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst x.
 have [_ [src [_ [f [pkt [p [_ [Found [Push Pos]]]]]]]]]:=
    CSRPortLoggedIssue.CSRPortLoggedIssue.origin _ _ _ _ _ _ Init Tail _ _ _ v NZ.
 rewrite Issued in Found. have Same:=Some_inj Found. subst src.
 have [phase [st [te [states [snap Value]]]]]:=RFCSRInstruction.logged_snap choices start _ _
  (RFCSRInstruction.issued _ _ _ _ Push) _ _ Tail. subst pkt.
 have Fields:=RFForwardFields.fields choices start _ _ _ _ _ Issued Push Pos _ _ Tail.
 have K:=Fields Kind1. have I:=Fields Src1.
 change (Store.acc 8503%num issue=C.fit (Fuint 1)
    (Store.acc (if p then 3349%num else 2921%num) (C.current_values st))) in K.
 change (Store.acc 8499%num issue=C.fit (Fuint 5)
    (Store.acc (if p then 3345%num else 2913%num) (C.current_values st))) in I.
 have A:=RFJointPCPacket.address snap p.
 have Raw:Store.acc (if p then 3349%num else 2921%num) (C.current_values st)=[::true].
 { have Path:=path_value snap _ _ _ _ (RFForwardDecode.kind p).
   unfold RFCSRFormat.pick in Path.
   rewrite Path ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in K.
   by rewrite Path -K. }
 have Z:=A Raw.
 change (Store.acc (if p then 3345%num else 2913%num) (C.current_values st)=zeros 5) in Z.
 rewrite Z in I.
 have [ph [state [ty [ss [Snap EqI]]]]]:=RFCSRInstruction.logged_snap choices start _ _
    (member _ _ Issued) _ _ Tail.
 rewrite -EqI in PC I |- *. exact (RFJointPCFlags.controls Snap PC I).
Qed.
Print Assumptions controls.
End RFJointPCControls.
