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
From NutFixed Require Import RFPortLoadEffects RFPortLoadValues RFPortLoadHistoryRAM
 RFPortLoadHistoryReport RFPortLoadHistoryLatch RFPortLoadHistoryBuffered
 RFPortLoadHistoryControl RFPortLoadHistoryOffset RFPortLoadHistoryLow RFPortLoadHistoryFire MemoryDataQueueDequeue.
Module RFLoadHistory.
Module Q := RFLoadBuffered.
Module A := RFLoadOffset.
Module D := MemoryDataQueueDequeue.MemoryDataQueueDequeue.
Import ReferenceLoads RFWriteback RFLaneEvent RFCommit RFCapture.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.pending C.type_env regs R.eval_module.

(* The log is newest first. The consuming edge can write a replacement.
   Byte, half and word results consume the preceding response register.
   Doublewords use the live backend bus on the result edge itself. *)
Definition schedule op r d older :=
 match byte_kind op with
 | Some _ => exists sent rest, older=sent::rest /\ Store.acc 11052%num sent=[::true] /\
     Store.acc 11052%num d=[::false] /\ RFLoadLow.operands op r sent
 | None => Store.acc 11052%num d=[::true] /\ low 3 (A.requested op r)=zeros 3
 end.
Inductive accepts e s prev past : Prop :=
 | commit op d stalls older :
   selected e s=Some (output op) -> wrote (index e) prev=true ->
   past=stalls++d::older -> owner past=Some d -> Store.acc 8279%num prev=from_nat 3 (code LsuLane) ->
   Store.acc 80153%num d=zeros 3 -> Store.acc 8366%num d=RFLoadControl.tagbits op ->
   Store.acc 11054%num s=[::true] -> Q.holds (prev::stalls) ->
   schedule op s d older -> accepts e s prev past.

Lemma hold_one newer d : Q.holds newer -> Store.acc 11052%num d=[::false] ->
 Q.holds (newer++[::d]).
Proof.
 move=> Kept Idle. induction Kept; first (constructor;[exact Idle|constructor]).
 constructor; assumption.
Qed.
Lemma inputs choices initial xs states s newer d older op :
 logged choices initial xs states (s::newer++d::older) ->
 Store.acc 11054%num s=[::true] -> Q.holds newer -> schedule op s d older ->
 RFLoadValues.inputs op s d.
Proof.
 move=> Log Pop Kept Timing.
 have [p [old [i [r [Past [Same Eval]]]]]]:=Q.peel _ _ _ _ _ _ Log. subst s.
 have Snap:=RFStorage.snapshot r.
 have Full:Q.nonempty (lane_store r):=D.nonempty Snap RFLoadRAM.Q.LoadAddress Pop.
 have Addr:=A.actual Snap op.
 change (Store.acc (address op) (lane_store r)=A.requested op (lane_store r)) in Addr.
 unfold RFLoadValues.inputs,RFLoadValues.read_word. rewrite Addr.
 unfold schedule in Timing. case Kind:(byte_kind op)=>[k|] in Timing *.
 - have [sent [rest [Eq [Written [Idle Operands]]]]]:=Timing. subst older.
   have Saved:=hold_one newer d Kept Idle.
   have Expanded:logged choices initial xs states
     (lane_store r::(newer++[::d])++sent::rest).
   { by rewrite -catA. }

   have [ys [prior Earlier]]:=RFProduct.suffix _ _ _ _ _ Past newer (d::sent::rest) Logic.eq_refl.
   have [py [oy [iy [v [Before [Dut _]]]]]]:=Q.peel _ _ _ _ _ _ Earlier. subst d.
   have [ph [oh [ih [h [_ [Prev _]]]]]]:=Q.peel _ _ _ _ _ _ Before. subst sent.
   have Captured:=RFLoadFire.reported (RFStorage.snapshot h) Written.
   have Data:=Q.word _ _ _ _ _ _ _ _ Expanded Full Captured Saved.
   have [Latch Offset]:=DUTLoadLatchValues.actual_raw_capture _ _ _ _ _ _ _ _ h v.
   split.
   + exact (Logic.eq_trans Latch (esym Data)).
   + rewrite Offset (A.small 64 _ Logic.eq_refl). exact (RFLoadLow.address_low h op _ Operands).
 - have [Written Aligned]:=Timing.
   split;last exact Aligned.
   have [ys [prior Earlier]]:=RFProduct.suffix _ _ _ _ _ Past newer (d::older) Logic.eq_refl.
   have [py [oy [iy [v [_ [Dut _]]]]]]:=Q.peel _ _ _ _ _ _ Earlier. subst d.
   have Captured:=RFLoadFire.reported (RFStorage.snapshot v) Written.
   exact (esym (Q.word _ _ _ _ _ _ _ _ Log Full Captured Kept)).
Qed.
Theorem checked choices initial xs states e s prev past :
 logged choices initial xs states (s::prev::past) ->
 accepts e s prev past -> RFLoads.accepts e s prev past.
Proof.
 move=> Log Event. destruct Event as [op d stalls older Sel Hit Eq Own Unit State Tag Pop Held Timing].
 subst past.
 have [ys [prior History]]:=RFProduct.suffix _ _ _ _ _ Log (s::prev::stalls) (d::older) Logic.eq_refl.
 have [p [old [i [v [_ [Dut _]]]]]]:=Q.peel _ _ _ _ _ _ History. subst d.
 have [Fun Ctrl]:=RFLoadControl.actual (RFStorage.snapshot v) op State Tag.
 have Read:=inputs _ _ _ _ _ (prev::stalls) _ _ op Log Pop Held Timing.
 exact (RFLSU.commit output tag RFLoads.conditions e s prev _ op _ stalls older
    Sel Hit Logic.eq_refl Own Unit Fun (conj Ctrl Read)).
Qed.
Print Assumptions checked.
End RFLoadHistory.
