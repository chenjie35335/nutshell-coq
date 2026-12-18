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
Module RFJointSignatureOne.
Import RFJointSignature RFJointSignatureSelect RFJointDestination.
Lemma distinct:uniq (map row_data writes).
Proof. vm_compute;reflexivity. Qed.
Lemma apart r rows:row_data r \notin map row_data rows ->
 forall x,List.In x rows -> row_data r<>row_data x.
Proof.
 move=> Diff x InX Same. rewrite Same in Diff.
 have Mem:=N.list_in_to_mem _ _ (List.in_map row_data rows x InX).
 by rewrite Mem in Diff.
Qed.
Lemma inject rows:uniq (map row_data rows) ->
 forall r t,List.In r rows -> List.In t rows -> row_data r=row_data t -> r=t.
Proof.
 elim:rows=>[|a rs IH];first by move=> _ r t.
 move/andP=>[Fresh Tail] r t [P|P] [Q|Q] Eq.
 - by rewrite -P -Q.
 - subst r. exact (False_ind _ (apart a rs Fresh t Q Eq)).
 - subst t. exact (False_ind _ (apart a rs Fresh r P (Logic.eq_sym Eq))).
 - exact (IH Tail r t P Q Eq).
Qed.
Definition writer s:=List.find (active s) writes.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp lanes R.eval_module writes columns.
Section Runtime.
Context {choices phase states state te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma cause r:List.In r writes -> active s r ->
 exists k,List.In k columns /\ row_data r=sink k /\ is_zero (Store.acc (gate k) s)=false.
Proof.
 move=> InR G. have [k [K /andP [/eqP Eq B]]]:=found r _ (N.all_list_member _ _ _ _ certified InR).
 exists k. exact (conj K (conj Eq (negbTE (elimT allP G (gate k) B)))).
Qed.
Theorem one r t:List.In r writes -> List.In t writes -> active s r -> active s t -> r=t.
Proof.
 move=> R T Live Other.
 have [a [A [E X]]]:=cause r R Live.
 have [b [B [F Y]]]:=cause t T Other.
 apply (inject writes distinct r t R T).
 rewrite E F. exact (RFJointSignatureUnique.unique snap a b A B X Y).
Qed.
Theorem actual r:List.In r writes -> active s r -> writer s=Some r.
Proof.
 move=> R Live. unfold writer.
 case E:(List.find (active s) writes)=>[t|].
 - have [M Hit]:=@List.find_some _ _ _ _ E.
   by rewrite (one t r M R Hit Live).
 - have Off:=@List.find_none _ _ _ E r R. by rewrite Live in Off.
Qed.
End Runtime.
Print Assumptions actual.
End RFJointSignatureOne.
