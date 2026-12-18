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
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutFixed Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutFixed Require Import RFPortShiftRef RFPortDivider RFPortDivUnsigned. From NutProof Require Import MUL64Arithmetic Word32SignExtensionFacts.
From NutFixed Require Import RFPortLoadBindings RFPortLoadRoute RFPortLoadReference RFPortLoadSelect RFPortLoadOffset RFPortLoadPartial RFPortLoadReferenceShift.
From NutFixed Require Import RFPortLoadHistoryIssue RFPortLoadHistoryOwner RFPortLoadHistoryControl
 RFPortLoadHistoryOffset RFPortLoadHistoryBuffered RFPortCSRHistory.
Module RFLoadLaunch.
Import ReferenceLoads RFWriteback RFLaneEvent RFCommit RFCapture.
Module I:=RFCSRIssue.
Module A:=RFLoadOffset.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Definition packet op issue := C.fit (Fuint 7) (Store.acc 8936%num issue)=RFLoadControl.tagbits op.
(* Narrow data arrive one edge before result capture. No later issue
   may replace the producing packet between response and result. *)
Definition schedule op r d issue older :=
 match byte_kind op with
 | Some _ => exists sent rest, older=sent::rest /\ Store.acc 11052%num sent=[::true] /\
   Store.acc 11052%num d=[::false] /\ Store.acc 80153%num sent=zeros 3 /\
   is_zero (Store.acc 8924%num sent)=true /\
   low 3 (Store.acc 8926%num issue)=low 3 (A.base op r) /\
   low 3 (Store.acc 8488%num issue)=low 3 (A.offset r)
 | None => Store.acc 11052%num d=[::true] /\ low 3 (A.requested op r)=zeros 3
 end.
Inductive accepts e s prev past : Prop :=
 | commit op d stalls older issue :
   selected e s=Some (output op) -> wrote (index e) prev=true ->
   past=stalls++d::older -> owner past=Some d -> Store.acc 8279%num prev=from_nat 3 (code LsuLane) ->
   Store.acc 80153%num d=zeros 3 -> I.issued older=Some issue -> packet op issue ->
   Store.acc 11054%num s=[::true] -> RFLoadBuffered.holds (prev::stalls) ->
   schedule op s d issue older -> accepts e s prev past.
Lemma transfer choices initial xs states op r d issue older :
 logged choices initial xs states (d::older) -> I.issued older=Some issue ->
 schedule op r d issue older -> RFLoadHistory.schedule op r d older.
Proof.
 move=> Log Issued.
 unfold schedule, RFLoadHistory.schedule. case:(byte_kind op)=>[k|];last by [].
 move=> [sent [rest [Past [Written [Held [Idle [NoIssue [Base Offset]]]]]]]]. subst older.
 cbn [I.issued] in Issued. rewrite NoIssue in Issued.
 have [p [old [i [v [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [_ [L R]]:=RFLoadIssue.joint _ _ _ _ _ _ _ Tail Issued.
 exists sent,rest. split;first reflexivity. split;first exact Written.
 split;first exact Held. split;first exact Idle.
 exact (conj (Logic.eq_trans L Base) (Logic.eq_trans R Offset)).
Qed.
Theorem checked choices initial xs states e s prev past :
 logged choices initial xs states (s::prev::past) -> accepts e s prev past ->
 RFLoadHistory.accepts e s prev past.
Proof.
 move=> Log Event.
 destruct Event as [op d stalls older issue Sel Hit Eq Own Unit Idle Issued Code Pop Held Timing].
 subst past.
 have [ys [prior History]]:=RFProduct.suffix _ _ _ _ _ Log (s::prev::stalls) (d::older) Logic.eq_refl.
 have [Fun _]:=RFLoadIssue.joint _ _ _ _ _ _ _ History Issued.
 exact (RFLoadHistory.commit _ _ _ _ op d stalls older Sel Hit Logic.eq_refl Own Unit Idle
   (Logic.eq_trans Fun Code) Pop Held (transfer _ _ _ _ op _ _ _ _ History Issued Timing)).
Qed.
Print Assumptions checked.
End RFLoadLaunch.
