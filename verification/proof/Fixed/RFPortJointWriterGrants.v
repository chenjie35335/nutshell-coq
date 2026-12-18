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
From NutFixed Require Import RFPortJointWriterDefined RFPortJointCSRNominal
 RFPortJointReportWrite RFPortJointSignatureFlags FixedCSRPermit FixedCSRSelect FixedCSRCommon.
Module RFJointWriterGrants.
Import RFJointSignature RFJointDestination RFJointSignatureOne RFJointZeroPath.
Definition op:=FixedCSRSelect.FixedCSRSelect.op.
Definition granted:=FixedCSRPermit.FixedCSRPermit.legal.
Definition contains f:=
 RFJointSignatureFlags.permits (op f) && all (fun r=>(RFJointDestinationCode.key r==op f) ==> (granted f \in row_flags r)) writes.
Lemma covered f:contains f.
Proof. destruct f;vm_compute; reflexivity. Qed.
Definition other q:=RFJointSignatureFlags.permits q && all (fun k=>q!=gate k) columns.
Lemma returns:other 45115%num /\ other 45344%num.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp columns writes.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem valid r :List.In r writes -> active s r -> RFJointCSRNominal.permitted s.
Proof.
 move=> In Live f On. have /andP[OK All]:=covered f.
 have E:=RFJointReportWrite.only snap r _ In Live OK.
 change (is_zero (Store.acc (op f) s)=false) in On.
 rewrite /ForwardNodes.CSRRead.enabled On in E.
 have /implyP F:=N.all_list_member _ _ _ _ All In.
 have Mem:=F (introT eqP (Logic.eq_sym (elimT eqP (Logic.eq_sym E)))).
 exact (negbTE (elimT allP Live _ Mem)).
Qed.
Theorem clean r:List.In r writes -> active s r -> cold s 65837%num.
Proof.
 move=> In Live.
 have [k [K [Key Hit]]]:=RFJointDestinationCode.cause r In.
 have On:=negbTE (elimT allP Live (gate k) Hit).
 have Off q:other q -> cold s q.
 { move/andP=>[OK List].
   have NZ:=N.all_list_member _ _ _ _ List K.
   have Sel:=RFJointSignatureFlags.selected snap _ _ K On OK.
   rewrite (negbTE NZ) in Sel. exact (negbFE Sel). }
 exact (RFJointCSRNominal.quiet snap (valid r In Live) (RFJointWriterDefined.legal snap k K On)
    (Off _ (proj1 returns)) (Off _ (proj2 returns))).
Qed.
End Run.
Print Assumptions clean.
End RFJointWriterGrants.
