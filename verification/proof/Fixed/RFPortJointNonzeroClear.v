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
From NutFixed Require Import RFPortJointSignature RFPortJointSignatureSelect RFPortJointSignatureUnique
 RFPortJointDestination CheckerSnapshot.
From NutFixed Require Import RFPortJointSignatureOne RFPortJointSignatureFlags RFPortJointDestinationCode
 RFPortJointImmOtherMask RFPortJointZeroPath RFPortJointZeroNodes ForwardNodes.
From NutFixed Require Import RFPortJointOffNodes RFPortJointReportWrite RFPortJointWriterGrants
 RFPortJointWBResult RFPortJointTicket RFPortJointDestinationISA RFPortJointFaultBlock CSRPortFetchPage CSRPortData EventPortShared.
Module RFJointNonzeroClear.
Import RFJointTicket RFJointDestination RFJointSignatureOne RFJointZeroPath.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp writes.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem no_fault:
 is_zero (Store.acc 11610%num s)=false ->
 rd s (RFJointDestinationISA.format s)<>0 ->
 CSRPortData.CSRPortData.active s 70270%num=false ->
 RFJointFaultBlock.memory s=false /\ CSRPortData.CSRPortData.active s 19315%num=false.
Proof.
 move=> Live NZ Jump.
 have [_ NotNop]:=RFJointWBResult.required snap NZ.
 have Page:=CSRPortFetchPage.CSRPortFetchPage.ordinary snap (negbT Live) NotNop.
 unfold RFJointDestinationISA.format,writer in NZ.
 case E:(List.find (active s) writes)=>[r|] in NZ;last by exfalso;apply NZ.
 have [In On]:=@List.find_some _ _ _ _ E.
 have [SP [SM [Br [M [Su U]]]]]:=RFJointOffNodes.quiet snap r In On.
 have [LM LP]:=RFJointReportWrite.clear snap r In On.
 have Bad:=RFJointWriterGrants.clean snap r In On.
 have [Z [A B]]:=EventPortShared.EventPortShared.access_clear snap.
 unfold cold in SP,SM,Br,M,Su,U,Bad.
 unfold CSRPortData.CSRPortData.active in Page,Jump.
 have Eq:=EventPortShared.EventPortShared.shared snap.
 change (~~is_zero (Store.acc 19315%num s)=(~~is_zero (Store.acc 65822%num s)) || ((~~is_zero (Store.acc 65828%num s)) || ((~~is_zero (Store.acc 65834%num s)) || ((~~is_zero (Store.acc 65837%num s)) || ((~~is_zero (Store.acc 70270%num s)) || ((~~is_zero (Store.acc 70608%num s)) || ((~~is_zero (Store.acc 70614%num s)) || ((~~is_zero (Store.acc 70621%num s)) || ((~~is_zero (Store.acc 70629%num s)) || ((~~is_zero (Store.acc 70649%num s)) || ((~~is_zero (Store.acc 70675%num s)) || ((~~is_zero (Store.acc 72336%num s)) || ((~~is_zero (Store.acc 75862%num s)) || ((~~is_zero (Store.acc 75864%num s)) || false)))))))))))))) in Eq.
 split.
 - by rewrite /RFJointFaultBlock.memory /CSRPortData.CSRPortData.active LP SP LM SM.
 - rewrite /CSRPortData.CSRPortData.active Eq Br Page Z Bad Jump M Su U SM LM SP LP A B. reflexivity.
Qed.
Theorem allowed x:
 is_zero (Store.acc 11610%num s)=false ->
 rd s (RFJointDestinationISA.format s)<>0 ->
 CSRPortData.CSRPortData.active s 70270%num=false ->
 RFJointFaultBlock.blocks s x=false.
Proof.
 move=> Live NZ Jump. have [Mem Trap]:=no_fault Live NZ Jump.
 by rewrite /RFJointFaultBlock.blocks Mem Trap !andbF.
Qed.
End Actual.
Print Assumptions allowed.
End RFJointNonzeroClear.
