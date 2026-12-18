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
From NutFixed Require Import RFPortJointDestinationPick RFPortJointSignature RFPortJointSignatureSelect.
Module RFJointDestinationCode.
Import RFJointDestinationPick RFJointSignature.
Definition key (r:write_row):=head 0%num (row_flags r).
Definition tagged r k:=(key r==gate k) && (gate k \in row_flags r).
Definition form r:=
 match row_destination r with
 | Some d=> if d==19664%num then full (key r)==Some (11,7)
   else (prime (key r)==Some (4,2)) || (prime (key r)==Some (9,7))
 | None=>(row_fixed_destination r==1) || (row_fixed_destination r==2)
 end.
Lemma table:all (fun r=>form r && has (tagged r) columns) writes.
Proof. vm_compute; reflexivity. Qed.
Lemma decode r (R:List.In r writes):form r.
Proof. exact (proj1 (elimT andP (N.all_list_member _ _ _ _ table R))). Qed.
Lemma found r ks:has (tagged r) ks -> exists k,List.In k ks /\ tagged r k.
Proof.
 elim:ks=>[|k ks IH] //=. move/orP=>[Here|Later].
 - exists k. split;first by left. exact Here.
 - have [a [InK Ok]]:=IH Later. exists a. split;first by right. exact Ok.
Qed.
Theorem cause r:List.In r writes -> exists k,List.In k columns /\ key r=gate k /\ gate k \in row_flags r.
Proof.
 move=> R. have /andP [_ Hit]:=N.all_list_member _ _ _ _ table R.
 have [k [K /andP [/eqP Eq H]]]:=found _ _ Hit.
 exists k. exact (conj K (conj Eq H)).
Qed.
Print Assumptions cause.
Print Assumptions decode.
End RFJointDestinationCode.
