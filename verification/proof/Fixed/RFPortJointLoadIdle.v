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
From NutFixed Require Import RFPortStorage RFPortIMC RFPortJoint RFPortPaired DUTAdd64Cone.
From NutFixed Require Import RFPortIntegerEffects.
From NutFixed Require Import RFPortJointDynamic RFPortJointOperands RFPortJointImmOwner RFPortJointLoadIssue
 RFPortLoadHistoryOwner RFPortLoadHistoryControl RFPortLoadHistoryBuffered RFPortLoadHistoryOffset RFPortLoadReference RFPortLoadISAName RFPortLoadEffects.
From NutFixed Require Import RFPortJointLoadPair RFPortJointLiteral RFPortJointFormatOwner RFPortJointFormat
 RFPortJointCycle RFPortLoadHistoryLow RFPortLoadHistoryIssue RFPortJointLoads.
From NutFixed Require Import RFPortJointReadAlign RFPortJointLoadCW RFPortJointLoadWindow RFPortJointUnitCapture RFPortJointThree RFPortJointActive.
From NutFixed Require Import RFPortJointLoadDispatch RFPortJointLoadPolicy RFPortJointWindow RFPortJointDispatch RFPortJointBus.
Module RFJointLoadIdle.
Import ReferenceLoads RFWriteback RFLaneEvent RFCommit RFCapture RFJointLoadWindow
 LoRunPrefixSamples.LoRunPrefixSamples RFJointLoadDispatch.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes.
Definition arrival op u w d older :=
 match byte_kind op with
 | Some _ => exists sent tail, older=sent::tail /\ accepted sent tail /\ quiet [::w;d] /\
     address_inputs op u w d sent tail
 | None => accepted d older /\ quiet [::w]
 end.
Definition load e u w past :=
 match past with
 | [::]=>False
 | d::older=>exists isa, let op:=RFLoadISAName.correct_reference_op isa in
   selected e u=Some (output op) /\ Store.acc 8367%num d=from_nat 3 (code LsuLane) /\
   Store.acc 8366%num d=RFLoadControl.tagbits op /\ arrival op u w d older
 end.
Definition idle (s:Store.t):=Store.acc 80153%num s=zeros 3.
Definition always choices inputs :=
 forall start xs rest previous sample states
 (v:edge_view choices (F.Cycle (size xs)) previous sample states),
 ProtocolRun.initial_run choices inputs start -> samples inputs=xs++sample::rest ->
 ProtocolRun.execute choices start xs previous -> idle (lane_store v).
Lemma every choices inputs start xs states stores :
 always choices inputs -> ProtocolRun.initial_run choices inputs start ->
 logged choices start xs states stores -> forall rest,samples inputs=xs++rest -> List.Forall idle stores.
Proof.
 move=> Invariant Init Log. induction Log as [|p prev past sample states st Log IH Eval Root]=>rest Split;first constructor.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have E:=Some_inj Root. subst st.
 rewrite -cats1 -catA in Split.
 constructor; last exact (IH _ Split).
 exact (Invariant start p rest prev sample states v Init Split (RFJointBus.execution _ _ _ _ _ Log)).
Qed.
Lemma recover e u w d older : List.Forall idle (d::older) ->
 load e u w (d::older) -> request e u w (d::older).
Proof.
 move=> Each [isa]. cbn zeta. move=> [Sel [Unit [Tag Arr]]].
 have Id:=List.Forall_inv Each. have Past:=List.Forall_inv_tail Each.
 exists isa. cbn zeta. split;first exact Sel. split;first exact Unit.
 split;first exact Id. split;first exact Tag.
 unfold arrival in Arr. unfold timing.
 case:(byte_kind _) => [k|] in Arr |- *;last exact Arr.
 destruct Arr as [sent [tail [E [Receive [Silent Address]]]]].
 subst older. exists sent,tail. exact (conj Logic.eq_refl (conj Receive (conj Silent (conj (List.Forall_inv Past) Address)))).
Qed.
Theorem reduce base rest effects choices inputs :
 always choices inputs ->
 RFJointDispatch.single choices inputs (RFJointLoadPolicy.combined base load rest effects) ->
 RFJointDispatch.single choices inputs (RFJointLoadPolicy.combined base request rest effects).
Proof.
 move=> Inv Ledger start xs states u w x older tail Init Seq Log Valid Fire Own EX.
 have [f [Common Route]]:=Ledger _ _ _ _ _ _ _ _ Init Seq Log Valid Fire Own EX.
 exists f. split;first exact Common.
 move=> lane In Index Hit Mode Prior.
 have [A|[B|C]]:=Route lane In Index Hit Mode Prior.
 - by left.
 - right. left. have All:=every _ _ _ _ _ _ Inv Init Log tail Seq.
   exact (recover _ _ _ _ _ (List.Forall_inv_tail (List.Forall_inv_tail All)) B).
 - by right;right.
Qed.
Print Assumptions reduce.
End RFJointLoadIdle.
