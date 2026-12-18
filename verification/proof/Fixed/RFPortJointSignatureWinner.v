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
From NutFixed Require Import RFPortJointSignatureOne RFPortJointDestination CheckerSnapshot.
Module RFJointSignatureWinner.
Import RFJointSignatureOne RFJointDestination.
Definition port s i source :=
 if source is Some r then
   if i==destination s r then Some (row_data r) else None
 else None.
Lemma different s i n rows :
 i != n -> (forall a,List.In a rows -> active s a -> destination s a=n) ->
 select_for s i rows=None.
Proof.
 elim:rows=>[|a rs IH] //=. move=> Diff Each.
 have Tail:=IH Diff (fun x M=>Each x (or_intror M)).
 case E:(active s a);last exact Tail.
 by rewrite (Each a (or_introl Logic.eq_refl) E) (negbTE Diff).
Qed.
Lemma project s i r rows :
 List.In r rows -> active s r -> (forall x,List.In x rows -> active s x -> x=r) ->
 select_for s i rows=port s i (Some r).
Proof.
 elim:rows=>[|a rs IH] //=. move=> Member Live Single.
 have Rest:forall x,List.In x rs -> active s x -> x=r:=fun x M=>Single x (or_intror M).
 case E:(active s a).
 - have Same:=Single a (or_introl Logic.eq_refl) E. subst a.
   cbn [andb port]. case Ne:(i==destination s r);first reflexivity.
   apply (different s i (destination s r) rs (negbT Ne)).
   move=> x M Act. by rewrite (Rest x M Act).
 - apply IH; [|exact Live|exact Rest].
   destruct Member as [Same|Ok];last exact Ok. by rewrite Same Live in E.
Qed.
Lemma empty s i rows : List.find (active s) rows=None -> select_for s i rows=None.
Proof.
 elim:rows=>[|a rs IH] //=. case:(active s a);first discriminate. exact IH.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp lanes R.eval_module writes.
Theorem winner {choices phase states state te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te) e :
 let s:=C.current_values state in is_zero (Store.acc 11610%num s)=false ->
 selected e s=port s (index e) (writer s).
Proof.
 move=> s Live. rewrite (RFJointDestination.actual snap Live).
 unfold writer. case E:(List.find (active s) writes)=>[r|];last exact (empty _ _ _ E).
 have [M Hit]:=@List.find_some _ _ _ _ E.
 exact (project _ _ _ _ M Hit (fun x InX On=>RFJointSignatureOne.one snap x r InX M On Hit)).
Qed.
Print Assumptions winner.
End RFJointSignatureWinner.
