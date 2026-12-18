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
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutUpdated Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutUpdated Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutUpdated Require Import RFPortShiftRef RFPortDivider RFPortDivUnsigned. From NutProof Require Import MUL64Arithmetic Word32SignExtensionFacts.
From NutUpdated Require Import RFPortLoadBindings RFPortLoadRoute RFPortLoadReference RFPortLoadSelect RFPortLoadOffset RFPortLoadPartial RFPortLoadReferenceShift.
From NutUpdated Require Import RFPortLoadHistoryLaunch RFPortLoadHistoryControl RFPortLoadHistoryOffset RFPortLoadHistoryBuffered RFPortCSRHistory RFPortCSRQueue RFPortCSRPush.
From NutUpdated Require CSRPortQueueRead CSRPortQueuePush PCPortQueue.
Module RFLoadDispatch.
Import ReferenceLoads RFWriteback RFLaneEvent RFCommit RFCapture.
Import CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
(* One selected instruction-queue packet supplies all decoded fields,
   including immediate and FU operation. Either enqueue port is allowed. *)
Lemma fields choices initial past issue f pkt p :
 RFCSRIssue.issued past=Some issue -> RFCSRPush.issued f past=Some (pkt,p) ->
 Store.acc 312%num issue=PCPortQueue.PCPortQueue.index f ->
 forall xs states, logged choices initial xs states past ->
 forall z, Store.acc (output z) issue=decoded z p pkt.
Proof.
 induction past as [|s ss IH]; first discriminate.
 cbn [RFCSRIssue.issued RFCSRPush.issued]. case E:(is_zero _); move=> Eq Src Pos xs states Log z;
 have [prefix [pre [i [w [Tail [Val _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 - exact (IH Eq Src Pos _ _ Tail z).
 - have V:=Some_inj Eq. subst issue. subst s.
   have H:RFCSRQueue.field_at (lane_store w) f z=decoded z p pkt:=
     RFCSRPush.capture _ _ _ _ _ _ Src _ _ _ _ _ w Tail z.
   exact (Logic.eq_trans (joint (RFStorage.snapshot w) f Pos z) H).
Qed.
Definition schedule op r d issue older p pkt :=
 match byte_kind op with
 | Some _ => exists sent rest, older=sent::rest /\ Store.acc 11052%num sent=[::true] /\
   Store.acc 11052%num d=[::false] /\ Store.acc 80141%num sent=zeros 3 /\
   is_zero (Store.acc 8924%num sent)=true /\
   low 3 (Store.acc 8926%num issue)=low 3 (RFLoadOffset.base op r) /\
   low 3 (decoded Immediate p pkt)=low 3 (RFLoadOffset.offset r)
 | None => Store.acc 11052%num d=[::true] /\ low 3 (RFLoadOffset.requested op r)=zeros 3
 end.
Inductive accepts e s prev past : Prop :=
 | commit op d stalls older issue f pkt p :
   selected e s=Some (ReferenceLoads.output op) -> wrote (ReferenceLayout.index e) prev=true ->
   past=stalls++d::older -> owner past=Some d -> Store.acc 8279%num prev=from_nat 3 (code LsuLane) ->
   Store.acc 80141%num d=zeros 3 -> RFCSRIssue.issued older=Some issue ->
   Store.acc 312%num issue=PCPortQueue.PCPortQueue.index f ->
   RFCSRPush.issued f older=Some (pkt,p) ->
   decoded Op p pkt=RFLoadControl.tagbits op ->
   Store.acc 11054%num s=[::true] -> RFLoadBuffered.holds (prev::stalls) ->
   schedule op s d issue older p pkt -> accepts e s prev past.
Theorem checked choices initial xs states e s prev past :
 logged choices initial xs states (s::prev::past) -> accepts e s prev past ->
 RFLoadLaunch.accepts e s prev past.
Proof.
 move=> Log Event.
 destruct Event as [op d stalls older issue f pkt p Sel Hit Eq Own Unit Idle Issued Pos Src Code Pop Held Timing].
 subst past.
 have [ys [prior Window]]:=RFProduct.suffix _ _ _ _ _ Log (s::prev::stalls) (d::older) Logic.eq_refl.
 have [py [oy [iy [v [History _]]]]]:=RFProduct.peel _ _ _ _ _ _ Window.
 have All:=fields _ _ _ _ _ _ _ Issued Src Pos _ _ History.
 have Func:=All Op. have Imm:=All Immediate. cbn [output] in Func,Imm.
 have Tag:RFLoadLaunch.packet op issue.
 { unfold RFLoadLaunch.packet. rewrite Func Code.
   apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width.
   apply size_from_nat. }
 refine (RFLoadLaunch.commit _ _ _ _ op d stalls older issue Sel Hit Logic.eq_refl Own Unit Idle Issued Tag Pop Held _).
 unfold RFLoadLaunch.schedule. rewrite Imm. exact Timing.
Qed.
Print Assumptions fields.
Print Assumptions checked.
End RFLoadDispatch.
