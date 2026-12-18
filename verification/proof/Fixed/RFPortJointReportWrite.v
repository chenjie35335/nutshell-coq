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
 RFPortJointReportRows RFPortJointReportStep RFPortJointReportReverse ForwardNodes.
Module RFJointReportWrite.
Import RFJointSignature RFJointDestination RFJointSignatureOne RFJointReportRows.
Definition one a :=RFJointSignatureFlags.permits (decode a) &&
 all (fun r=> (RFJointDestinationCode.key r==decode a) ==> (permit a \in row_flags r)) writes.
Lemma ready :all one rows.
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp columns writes rows.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem only r x :List.In r writes -> active s r ->
 RFJointSignatureFlags.permits x ->
 ForwardNodes.CSRRead.enabled s x=(x==RFJointDestinationCode.key r).
Proof.
 move=> In Live OK. have [k [K [Key Hit]]]:=RFJointDestinationCode.cause r In.
 have On:=negbTE (elimT allP Live (gate k) Hit).
 rewrite Key. exact (RFJointSignatureFlags.selected snap k x K On OK).
Qed.
Theorem clear r:List.In r writes -> active s r ->
 is_zero (Store.acc 70649%num s)=true /\ is_zero (Store.acc 72336%num s)=true.
Proof.
 move=> In Live. apply (RFJointReportReverse.clear snap).
 move=> a A [Hit Low].
 have /andP[OK All]:=N.all_list_member _ _ _ _ ready A.
 have E:=only r _ In Live OK.
 rewrite /ForwardNodes.CSRRead.enabled Hit in E.
 have /implyP F:=N.all_list_member _ _ _ _ All In.
 have Mem:=F (introT eqP (Logic.eq_sym (elimT eqP (Logic.eq_sym E)))).
 have Gate:=negbTE (elimT allP Live _ Mem). by rewrite Gate in Low.
Qed.
End Run.
Print Assumptions clear.
End RFJointReportWrite.
