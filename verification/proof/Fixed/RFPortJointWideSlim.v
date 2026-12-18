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
From NutFixed Require Import RFPortShift RFPortCompare RFPortJointMultiply.
From NutFixed Require Import RFPortJointDynamic RFPortJointMixed RFPortJointWordReads RFPortJointRegister
 RFPortJointImmOwner RFPortALUWord RFPortJointRouted.
Module RFJointWideSlim.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes RFArithmetic.families.
Inductive origin := Regular (a:RFJointRouted.origin) | WordColumn (c:RFJointWordReads.column) | Immed.
Definition source a :=match a with
 | Regular r=>RFJointRouted.sink r | WordColumn c=>RFJointWordReads.output c | Immed=>52564%num end.
Definition issue a r u w newer x older :=
 match a with
 | Regular b=>RFJointRouted.issued b r u w newer x older
 | WordColumn c=>List.In c RFJointWordReads.columns /\ RFJointOperands.access (to_nat (Store.acc (RFJointWordReads.addr c) u)) r w newer x older
 | Immed=>r=true /\ RFJointImmOwner.source u older end.
Lemma operand old (Valid:RFJoint.proved old) choices init start xs final u w newer x older a r :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (u::w::newer++x::older) ->
 RFJointCycle.all_before old (w::newer++x::older) ->
 issue a r u w newer x older ->
 Store.acc (source a) u=Store.acc (RFJointOperands.port false r) x.
Proof.
 move=> Init Log Earlier. destruct a as [b|c|].
 - exact (RFJointMixed.operand _ Valid _ _ _ _ _ _ _ _ _ _ b r Init Log Earlier).
 - move=> [K Access].
   have Exec:=RFJointOperands.execution _ _ _ _ _ Log.
   have [st [Root [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Exec.
   have [p [s [i [v [Log1 [_ [st1 [te [Snap U]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst st.
   have Nonempty:=RFJointOperands.samples _ _ _ _ _ _ Log.
   have X0:=proj2 (RFJointReads.zero _ _ _ _ _ _ Init Hist) Nonempty.
   have Old:=RFJointReads.H.prior _ Valid _ _ _ _ _ _ _ Init Hist Log Earlier.
   rewrite (RFJointOperands.bus _ _ _ _ _ _ _ _ _ _ false r _ Init Log Access).
   have H:=RFJointWordReads.read Snap c K _ Old X0. rewrite U in H. exact H.
 - move=> [-> Imm]. exact (RFJointImmOwner.actual _ _ _ _ _ _ _ _ _ _ Init Log Imm).
Qed.
Inductive operation : VarOrder.T -> nat -> origin -> origin -> Prop :=
 | alu f a b : List.In f RFArithmetic.families -> RFALU.alu (RFArithmetic.op f) ->
    RFArithmetic.left f=source a -> RFArithmetic.right f=source b ->
    operation (RFArithmetic.out f) (RFALU.function (RFArithmetic.op f)) a b
 | sh k a b : RFShift.left k=source a -> RFShift.right k=source b -> operation (RFShift.output k) (RFShift.tag k) a b
 | lt k : List.In k [::RFCompare.SLTI;RFCompare.SLTIU] -> operation (RFCompare.output k) (RFCompare.tag k) (Regular (RFJointRouted.Direct false)) Immed
 | word k a b : RFALUWord.left k=source a -> RFALUWord.right k=source b -> operation (RFALUWord.output k) (RFALUWord.tag k) a b.
Inductive accepts e u w past : Prop :=
 | commit n tag x newer older a b :
   operation n tag a b -> selected e u=Some n -> wrote (index e) w=true ->
   past=newer++x::older -> owner past=Some x ->
   Store.acc 8279%num w=from_nat 3 0 ->
   Store.acc 76115%num x=from_nat 7 tag ->
   issue a false u w newer x older -> issue b true u w newer x older -> accepts e u w past.
Definition rules:=RFJoint.union RFIntegerEffects.rules RFALUWord.accepts.
Theorem checked:RFJoint.proved rules.
Proof. exact (RFJoint.combine _ _ RFIntegerEffects.verified RFALUWord.checked). Qed.
Theorem verified:RFJointDynamic.realizes accepts rules.
Proof.
 move=> old Valid choices init start xs final u w past Init Log Earlier e
   [n tag x newer older a b Kind Sel Hit Hist Own FU Code Lhs Rhs].
 subst past.
 have Left:Store.acc (source a) u=Store.acc 76117%num x:=
    operand _ Valid _ _ _ _ _ _ _ _ _ _ a false Init Log Earlier Lhs.
 have Right:Store.acc (source b) u=Store.acc 76116%num x:=
    operand _ Valid _ _ _ _ _ _ _ _ _ _ b true Init Log Earlier Rhs.
 have Fit r:C.fit (Fuint 64) (Store.acc (RFJointOperands.port false r) x)=Store.acc (RFJointOperands.port false r) x.
 { have [p [st Tail]]:=RFProduct.suffix _ _ _ _ _ Log (u::w::newer) (x::older) Logic.eq_refl.
   have [px [sx [ix [v [_ [_ [stx [te [Snap Eq]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
   have H:=RFJointOperands.value Snap false r. cbn zeta in H. rewrite Eq in H.
   by rewrite H RFJointOperands.T.fit_uint_low low_low. }
 destruct Kind as [f a b Member Op L R|k a b L R|k Cases|k a b L R].
 - left. apply RFJointMultiply.inject.
   apply (RFJoint.alu _ _ _ _ f x Member Op Sel Hit Own FU Code).
   + rewrite L. exact (RFJointRegister.fitted _ _ _ _ Left (Fit false)).
   + rewrite R. exact (RFJointRegister.fitted _ _ _ _ Right (Fit true)).
 - do 10 left. right.
   apply (RFPaired.commit RFShift.output RFShift.tag RFShift.operands _ _ _ _ k x Sel Hit Own FU Code).
   rewrite /RFShift.operands L R. exact (conj Left Right).
 - do 9 left. right.
   apply (RFPaired.commit RFCompare.output RFCompare.tag RFCompare.operands _ _ _ _ k x Sel Hit Own FU Code).
   split.
   + change (Store.acc 30773%num u=Store.acc 76117%num x) in Left.
     rewrite Left -RFJointOperands.T.fit_uint_low. exact (Fit false).
   + destruct Cases as [<-|[<-|[]]];exact Right.
 - right. apply (RFPaired.commit RFALUWord.output RFALUWord.tag RFALUWord.operands _ _ _ _ k x Sel Hit Own FU Code).
   rewrite /RFALUWord.operands L R. exact (conj Left Right).
Qed.
Print Assumptions checked.
Print Assumptions verified.
End RFJointWideSlim.
