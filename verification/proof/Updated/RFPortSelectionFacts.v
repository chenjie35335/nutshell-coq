From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutUpdated Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutUpdated Require Import RFPortStorage.
From NutUpdated Require Import RFPortJoint.
Module RFSelectionFacts.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma winner_origin cfg s rows id : RFEffect.winner cfg s rows=Some id ->
 exists earlier row later,
  rows=earlier++row::later /\
  all (fun r=> ~~row_active cfg s r) earlier=true /\
  row_active cfg s row=true /\ row_data row=id.
Proof.
 induction rows as [|r rows IH]; first discriminate.
 cbn [RFEffect.winner]. case Active:(row_active cfg s r).
 - move=>Same. have Id:=Some_inj Same.
   exists [::],r,rows. repeat split;try reflexivity;assumption.
 - move=>Select. have [earlier [row [later [Eq [Quiet [Hit Id]]]]]]:=IH Select.
   exists(r::earlier),row,later. split;first by rewrite Eq.
   split;first by rewrite /= Active Quiet.
   exact(conj Hit Id).
Qed.
Theorem selected_origin e s id : RFLocalStep.selected e s=Some id ->
 is_zero(Store.acc 11610%num s)=false /\
 exists earlier row later,
  ReferenceLayout.writes=earlier++row::later /\
  all (fun r=> ~~row_active (ReferenceLayout.config e) s r) earlier=true /\
  row_active (ReferenceLayout.config e) s row=true /\ row_data row=id.
Proof.
 rewrite /RFLocalStep.selected. case Enable:(is_zero(Store.acc 11610%num s));first discriminate.
 move=>Select. split;first reflexivity. exact(winner_origin _ _ _ _ Select).
Qed.
Lemma active_destination e s row : row_active (ReferenceLayout.config e) s row=true ->
 ReferenceLayout.index e =
 match row_destination row with Some dst=>to_nat(Store.acc dst s)|None=>row_fixed_destination row end.
Proof. move/andP=>[_ /eqP Dest]. exact Dest. Qed.
Print Assumptions selected_origin.
Print Assumptions active_destination.
End RFSelectionFacts.
