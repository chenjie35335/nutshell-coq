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
From NutFixed Require Import RFPortJointSignature RFPortJointSignatureMask CheckerSnapshot.
Module RFJointSignatureSelect.
Import RFJointSignature.
Definition paired r k:=(row_data r==sink k) && (gate k \in row_flags r).
Lemma certified:all (fun r=>has (paired r) columns) writes.
Proof. vm_compute; reflexivity. Qed.
Lemma found r ks:has (paired r) ks -> exists k,List.In k ks /\ paired r k.
Proof.
 elim:ks=>[|k ks IH] //=. move/orP=>[Here|Later].
 - exists k. split;first by left. exact Here.
 - have [a [InK Ok]]:=IH Later. exists a. split;first by right. exact Ok.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp lanes R.eval_module writes columns.
Lemma scan cfg s rows output:all (fun r=>has (paired r) columns) rows ->
 RFEffect.winner cfg s rows=Some output ->
 exists k,List.In k columns /\ output=sink k /\ is_zero (Store.acc (gate k) s)=false.
Proof.
 elim:rows=>[|r tail IH];first by move=> _.
 move/andP=> [V T]. cbn [RFEffect.winner].
 case E:(row_active cfg s r);last exact (IH T).
 move=> Hit. have Eq:=Some_inj Hit.
 have [k [K /andP [/eqP Data Key]]]:=found _ _ V.
 exists k. split;first exact K. split;first exact (Logic.eq_trans (Logic.eq_sym Eq) Data).
 move/andP:E=>[G _]. exact (negbTE (elimT allP G (gate k) Key)).
Qed.
Theorem signature {choices phase states state te}
 (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te) e output :
 let s:=C.current_values state in
 selected e s=Some output ->
 exists k,List.In k columns /\ output=sink k /\
 RFJointSignatureMask.pattern k (Store.acc 19145%num s).
Proof.
 move=> s. unfold selected. case:(is_zero _);first discriminate.
 move=> Select. have [k [K [Eq Live]]]:= scan _ _ _ _ certified Select.
 exists k. exact (conj K (conj Eq (RFJointSignatureMask.from_gate snap k K Live))).
Qed.
Print Assumptions signature.
End RFJointSignatureSelect.
