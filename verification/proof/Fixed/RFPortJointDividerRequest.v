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
From NutFixed Require Import RFPortForwardOperands RFPortForwardHazard RFPortForwardIssue RFPortForwardLedger RFPortForwardSchedule RFPortCSRHistory.
From NutFixed Require Import RFPortJointReads RFPortForwardBank ForwardNodes.
From NutFixed Require Import RFPortJointOperands RFPortJointCycle RFPortDivUnsigned RFPortMulMore RFPortIntegerEffects.
From NutFixed Require Import RFPortJointDividerFormat RFPortJointUnsignedOwner RFPortDivider
 RFPortSignedOwner RFPortSignedWordOwner.
Module RFJointDividerRequest.
Module E:=RFIntegerEffects.
Module J:=RFJoint.
Module Fmt:=RFJointDividerFormat.
Module O:=RFJointOperands.
Module CYC:=RFJointCycle.
Module K:=DUTDivideControl.
Module U:=RFJointUnsignedOwner.
Module D:=RFSignedOwner.
Module W:=RFSignedWordOwner.
Import RFDivide.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes.
Definition request t u w past x tail :=
 is_zero (Store.acc 79738%num x)=false /\ Store.acc 76045%num x=from_nat 7 t /\
 exists newer,past=newer++x::tail /\ forall r,O.issued r u w newer x tail.
Definition lhs t u:=Fmt.format t (Store.acc 30773%num u).
Definition rhs t u:=Fmt.format t (Store.acc 50550%num u).
Definition inputs t u x :=
 Store.acc 79605%num x=lhs t u /\ Store.acc 79603%num x=rhs t u.
Lemma launch choices init start xs final u w past t :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (u::w::past) ->
 CYC.all_before E.rules (w::past) -> List.In t K.tags ->
 forall x tail,request t u w past x tail -> inputs t u x.
Proof.
 move=>Init Log Earlier Tag x tail [Fire [Code [newer [Eq Both]]]]. subst past.
 have [p [st Tail]]:=RFProduct.suffix _ _ _ _ _ Log (u::w::newer) (x::tail) Logic.eq_refl.
 have [px [sx [ix [v [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have Take r:=O.operand _ E.verified choices init start xs final u w newer x tail true r
    Init Log Earlier (Both r).
 have Left:Store.acc 30773%num u=Store.acc 76047%num x:=Take false.
 have Right:Store.acc 50550%num u=Store.acc 76046%num x:=Take true.
 subst x. unfold inputs,lhs,rhs. rewrite Left Right.
 exact (conj (Fmt.selected v false _ Tag Code) (Fmt.selected v true _ Tag Code)).
Qed.
(* Capture and holding are stated only with index, opcode, and control facts.
   The actor selecting the operands is the recorded issue event in request. *)
Section Machine.
Variables (t:nat) (u w:Store.t) (past:seq Store.t).
Inductive owner : Store.t->seq Store.t->Prop :=
 | born x after tail : request t u w past x tail -> owner after (x::tail)
 | keep x after tail : owner x tail -> is_zero (Store.acc 79738%num x)=true -> owner after (x::tail).
Variable setup : Store.t->Prop.
Variable start:Z.
Inductive schedule:Z->Store.t->seq Store.t->Prop :=
 | shift x after tail : owner x tail -> setup x -> schedule start after (x::tail)
 | iterate n x after tail : schedule n x tail -> controls true x -> (n<64)%Z ->
   schedule (n+1)%Z after (x::tail).
End Machine.
Section Actual.
Variables (t:nat) (u w:Store.t) (past:seq Store.t).
Hypothesis port:forall x tail,request t u w past x tail -> inputs t u x.
Lemma original_U : List.In t [::5;7;13;15] ->
 forall s tail, owner t u w past s tail -> U.owner (lhs t u) (rhs t u) s tail.
Proof.
 move=> Op s tail Own. induction Own as [x after tail Birth|x after tail Old IH Quiet].
 - apply U.born. have Ports:=port _ _ Birth. have [Fire [Code _]]:=Birth.
   split;first exact Fire. split;last exact Ports. exists t;exact (conj Op Code).
 - apply U.retained;[exact IH|exact Quiet].
Qed.
Theorem schedule_U start : List.In t [::5;7;13;15] -> forall count s tail,
 schedule t u w past (U.setup (lhs t u) (rhs t u) start) start count s tail ->
 U.schedule (lhs t u) (rhs t u) start count s tail.
Proof.
 move=> Op count s tail Run. induction Run as [x after tail Own Setup|i x after tail Prior IH Ctl Bound].
 - apply U.shift;[exact (original_U Op _ _ Own)|exact Setup].
 - apply U.iterate;[exact IH|exact Ctl|exact Bound].
Qed.
Lemma original_D : List.In t [::4;6] ->
 forall s tail, owner t u w past s tail -> D.owner (lhs t u) (rhs t u) s tail.
Proof.
 move=> Op s tail Own. induction Own as [x after tail Birth|x after tail Old IH Quiet].
 - apply D.born. have Ports:=port _ _ Birth. have [Fire [Code _]]:=Birth.
   split;first exact Fire. split;last exact Ports. exists t;exact (conj Op Code).
 - apply D.retained;[exact IH|exact Quiet].
Qed.
Theorem schedule_D start : List.In t [::4;6] -> forall count s tail,
 schedule t u w past (D.setup (lhs t u) (rhs t u) start) start count s tail ->
 D.schedule (lhs t u) (rhs t u) start count s tail.
Proof.
 move=> Op count s tail Run. induction Run as [x after tail Own Setup|i x after tail Prior IH Ctl Bound].
 - apply D.shift;[exact (original_D Op _ _ Own)|exact Setup].
 - apply D.iterate;[exact IH|exact Ctl|exact Bound].
Qed.
Lemma original_W : List.In t [::12;14] ->
 forall s tail, owner t u w past s tail -> W.owner (lhs t u) (rhs t u) s tail.
Proof.
 move=> Op s tail Own. induction Own as [x after tail Birth|x after tail Old IH Quiet].
 - apply W.born. have Ports:=port _ _ Birth. have [Fire [Code _]]:=Birth.
   split;first exact Fire. split;last exact Ports. exists t;exact (conj Op Code).
 - apply W.retained;[exact IH|exact Quiet].
Qed.
Theorem schedule_W start : List.In t [::12;14] -> forall count s tail,
 schedule t u w past (D.setup (lhs t u) (rhs t u) start) start count s tail ->
 W.schedule (lhs t u) (rhs t u) start count s tail.
Proof.
 move=> Op count s tail Run. induction Run as [x after tail Own Setup|i x after tail Prior IH Ctl Bound].
 - apply W.shift;[exact (original_W Op _ _ Own)|exact Setup].
 - apply W.iterate;[exact IH|exact Ctl|exact Bound].
Qed.
End Actual.
End RFJointDividerRequest.
