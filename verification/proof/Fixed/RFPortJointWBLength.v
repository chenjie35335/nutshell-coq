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
From NutFixed Require Import RFPortJointSignature RFPortJointSignatureOne RFPortJointWBNonzero
 RFPortJointTicket RFPortJointDestination RFPortJointDestinationISA CheckerSnapshot.
From NutFixed Require Import RFPortJointSignatureBits RFPortJointSignatureMask.
Module RFJointWBLength.
Import RFJointTicket RFJointSignatureOne RFJointDestinationISA RFJointSignature RFJointSignatureMask.
Definition suffix k:=extract 1 0 (padded (literal k)).
Lemma check:all (fun k=> RFJointSignatureBits.fixes k 1 0 (suffix k) &&
  ((suffix k != [::true;true]) || all (fun r=> (row_data r != sink k) || (row_destination r==Some 19664%num)) writes)) columns.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes columns.
Theorem full_word {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let s:=C.current_values st in rd s (RFJointDestinationISA.format s)<>0 ->
 extract 1 0 (Store.acc 19145%num s)=[::true;true] -> RFJointDestinationISA.format s=Full.
Proof.
 move=> s. unfold RFJointDestinationISA.format,writer.
 case E:(List.find (RFJointDestination.active s) writes)=>[r|];last by move=> Bad;exfalso;apply Bad.
 move=> NZ Word. have [R Hit]:=@List.find_some _ _ _ _ E.
 have [k [K [Eq G]]]:=RFJointSignatureOne.cause r R Hit.
 have /andP [Fix Rows]:=N.all_list_member _ _ _ _ check K.
 have Pat:=RFJointSignatureMask.from_gate snap k K G.
 have Low:=RFJointSignatureBits.field k 1 0 (suffix k) _ Logic.eq_refl Fix Pat.
 rewrite Word in Low. rewrite -Low eqxx /= in Rows.
 have Test:=N.all_list_member _ _ _ _ Rows R.
 rewrite Eq eqxx /= in Test. by rewrite /shape (eqP Test) eqxx.
Qed.
Print Assumptions full_word.
End RFJointWBLength.
