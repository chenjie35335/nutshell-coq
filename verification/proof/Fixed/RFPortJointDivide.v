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
From NutFixed Require Import RFPortJointDividerRequest RFPortJointDividerFormat RFPortJointUnsignedOwner
 RFPortDivider RFPortDivUnsignedWord RFPortSignedDIV RFPortSignedREM RFPortSignedWord RFPortJointRegister.
Module RFJointDivide.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Module RE:=RFJointDividerRequest.
Module J:=RFJoint.
Module CYC:=RFJointCycle.
Module E:=RFIntegerEffects.
Module U:=RFDivideUnsigned.
Module UW:=RFDivideUnsignedWord.
Module SD:=RFSignedDIV.
Module SR:=RFSignedREM.
Module SW:=RFSignedWord.
Module Fmt:=RFJointDividerFormat.
Module A:=RFJointUnsignedOwner.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes.
Inductive op:=DIV|REM|Word(k:SW.kind)|Unsigned(k:U.kind)|UnsignedWord(k:UW.kind).
Definition tag k:=match k with DIV=>4|REM=>6|Word o=>SW.tag o|Unsigned o=>U.tag o|UnsignedWord o=>UW.tag o end.
Definition output k:=match k with DIV=>SD.output tt|REM=>SR.output tt|Word o=>SW.output o|Unsigned o=>U.output o|UnsignedWord o=>UW.output o end.
Lemma tags k:List.In (tag k) DUTDivideControl.tags.
Proof. destruct k as [| |[]|[]|[]];cbn[tag SW.tag U.tag UW.tag DUTDivideControl.tags List.In];tauto. Qed.
Definition setup k u start :=
 let t:=tag k in
 if DUTDivideControl.signed t then RE.D.setup (RE.lhs t u) (RE.rhs t u) start
 else A.setup (RE.lhs t u) (RE.rhs t u) start.
Inductive accepts e u w past:Prop :=
 | commit k d stalls older start :
   selected e u=Some (output k) -> wrote (index e) w=true ->
   past=stalls++d::older -> owner past=Some d ->
   Store.acc 8279%num w=from_nat 3 (code MduLane) ->
   Store.acc 76045%num d=from_nat 7 (tag k) ->
   RE.schedule (tag k) u w past (setup k u start) start 64%Z d older ->
   accepts e u w past.
Lemma positive x:to_Zpos (low 32 x ++ zeros 32)=to_Zpos (low 32 x).
Proof. by rewrite to_Zpos_cat to_Zpos_zeros Z.mul_0_l Z.add_0_r. Qed.
Lemma form_unsigned t u w past:
 (forall x tail, RE.request t u w past x tail -> RE.inputs t u x) ->
 List.In t [::5;7;13;15] ->
 forall choices start xs states d older n,
 logged choices start xs states (d::older) ->
 RE.schedule t u w past (A.setup (RE.lhs t u) (RE.rhs t u) n) n 64%Z d older ->
 Store.acc 79718%num d=[::false] /\ Store.acc 79720%num d=[::false] /\
 RFDividerHistory.timed (to_Zpos (RE.lhs t u)) (to_Zpos (RE.rhs t u)) n 64%Z d older.
Proof.
 move=> Ports In choices start xs states d older n Log Schedule.
 have T:=RE.schedule_U t u w past Ports n In _ _ _ Schedule.
 exact (A.finish _ _ _ _ _ _ _ _ _ Log T).
Qed.
Theorem verified : CYC.interprets accepts.
Proof.
 move=> choices init start xs final u w past Init Log Earlier e
  [k d stalls older n Sel Hit Hist Own FU Code Schedule].
 have Inputs:=RE.launch choices init start xs final u w past (tag k) Init Log Earlier (tags k).
 have [p [st Tail]]:=RFProduct.suffix _ _ _ _ _ Log (u::w::stalls) (d::older) ltac:(by rewrite Hist).
 destruct k as [| |k|k|k].
 - do 3 left. right.
   apply (RFMDU.commit SD.output SD.tag SD.conditions _ _ _ _ tt d stalls older Sel Hit Hist Own FU Code).
   exists n. exact (RE.schedule_D 4 u w past Inputs n (or_introl Logic.eq_refl) _ _ _ Schedule).
 - do 2 left. right.
   apply (RFMDU.commit SR.output SR.tag SR.conditions _ _ _ _ tt d stalls older Sel Hit Hist Own FU Code).
   exists n. exact (RE.schedule_D 6 u w past Inputs n (or_intror (or_introl Logic.eq_refl)) _ _ _ Schedule).
 - left. right.
   apply (RFMDU.commit SW.output SW.tag SW.conditions _ _ _ _ k d stalls older Sel Hit Hist Own FU Code).
   exists n. destruct k.
   + exact (RE.schedule_W 12 u w past Inputs n (or_introl Logic.eq_refl) _ _ _ Schedule).
   + exact (RE.schedule_W 14 u w past Inputs n (or_intror (or_introl Logic.eq_refl)) _ _ _ Schedule).
 - do 5 left. right.
   apply (RFMDU.commit U.output U.tag U.conditions _ _ _ _ k d stalls older Sel Hit Hist Own FU Code).
   destruct k.
   + have [Q [R T]]:=form_unsigned 5 u w past Inputs ltac:(by left) _ _ _ _ _ _ n Tail Schedule.
     split;first exact Q. by exists n.
   + have [Q [R T]]:=form_unsigned 7 u w past Inputs ltac:(right;by left) _ _ _ _ _ _ n Tail Schedule.
     split;first exact R. by exists n.
 - do 4 left. right.
   apply (RFMDU.commit UW.output UW.tag UW.conditions _ _ _ _ k d stalls older Sel Hit Hist Own FU Code).
   destruct k.
   + have [Q [R T]]:=form_unsigned 13 u w past Inputs ltac:(do 2 right;by left) _ _ _ _ _ _ n Tail Schedule.
     split;first exact Q. exists n. rewrite -!positive. exact T.
   + have [Q [R T]]:=form_unsigned 15 u w past Inputs ltac:(do 3 right;by left) _ _ _ _ _ _ n Tail Schedule.
     split;first exact R. exists n. rewrite -!positive. exact T.
Qed.
Definition combined:=J.union RFJointRegister.combined accepts.
Lemma union_verified : CYC.interprets combined.
Proof.
 move=> choices init start xs final u w past Init Log Earlier e [Reg|Divide].
 - exact (RFJointRegister.union_verified _ _ _ _ _ _ _ _ Init Log Earlier e Reg).
 - exact (verified _ _ _ _ _ _ _ _ Init Log Earlier e Divide).
Qed.
Theorem generated choices inputs result :
 generated_lo_run choices inputs=Some result ->
 CYC.supported combined choices inputs result ->
 RFIMC.nonzero_gprs choices inputs result.
Proof. exact (CYC.generated combined union_verified choices inputs result). Qed.
Print Assumptions verified.
Print Assumptions generated.
End RFJointDivide.
