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
Module RFJointOffNodes.
Import RFJointSignature RFJointDestination RFJointSignatureOne RFJointZeroNodes RFJointZeroPath.
Definition off q:=RFJointImmOtherMask.permits q && all (fun k=>q!=gate k) columns.
Lemma table:all off controls.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp columns writes controls.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem blocked r :List.In r writes -> active s r -> forall q,q \in controls -> cold s q.
Proof.
 move=> In Live q H.
 have [k [K [Key Hit]]]:=RFJointDestinationCode.cause r In.
 have On:=negbTE (elimT allP Live (gate k) Hit).
 have /andP[Perm X]:=elimT allP table q H.
 have E:=RFJointImmOtherMask.selected snap k q K On Perm.
 have NZ:=N.all_list_member _ _ _ _ X K.
 rewrite (negbTE NZ) in E. exact (negbFE E).
Qed.
Theorem quiet r:List.In r writes -> active s r ->
 cold s 70675%num /\ cold s 70629%num /\ cold s 65822%num /\
 cold s 70608%num /\ cold s 70614%num /\ cold s 70621%num.
Proof.
 move=> In Live. have Off:=blocked r In Live.
 split;first exact (off70675 snap Off).
 split;first exact (off70629 snap Off).
 split;first exact (off65822 snap Off).
 split;first exact (off70608 snap Off).
 split;first exact (off70614 snap Off).
 exact (off70621 snap Off).
Qed.
End Run.
Print Assumptions quiet.
End RFJointOffNodes.
