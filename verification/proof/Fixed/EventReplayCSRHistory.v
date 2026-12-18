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
From NutFixed Require Import DUTAdd64Cone RFPortArithmetic RFPortLocalStep.

From NutFixed Require Import RFPortWriteback RFPortStorage CSRPortCursorBase
 RFPortProduct RFPortJoint CheckerRowsExact CSRPortLog.
From NutProof Require DUTImmediatePayloadFormats Word32SignExtensionFacts SignedWordQuotientAgreement.
From NutProof Require Import LoRFInitializationFacts.
From NutFixed Require Import RFPortCapture RFPortCommit RFPortJointUnitRegister RFPortJointUnitCapture RFPortJointLaneHistory RFPortJointUnitRange RFPortCompare RFPortLink
 RFPortLoadReference RFPortLoadReferenceShift FixedCSRReadResult FixedCSRCommon FixedCSRReadPorts
 FixedCSRPrefixWires FixedCSRPrefixTypes FixedCSRPresence FixedCSRXLen CSRPortCompressedRead CSRPortResetRun EventPortCommit
 RFPortCLUIReference RFPortDivUnsigned RFPortDivUnsignedWord RFPortMulMoreBindings RFPortShiftRef RFPortSignedReferenceSelect RFPortSignedRemainderSelect RFPortSignedWordReference RFPortWordReference.
From NutProof Require SLLWArithmeticFacts SRLWArithmeticFacts SRAWArithmeticFacts.
From NutFixed Require Import RFPortALU RFPortLogical RFPortShiftDUT RFPortWordDUT RFPortSub RFPortLoadRoute
 RFPortSignedDIV RFPortSignedREM RFPortSignedWord RFPortMul RFPortJointCSRDUT RFPortCSRVisible
 CheckerSnapshot CheckerWiring RFPortLoadEffects.
From NutFixed Require Import RFPortJointEffects RFPortJointReads RFPortJointCompressed RFPortJointWordReads
 RFPortJointRouted RFPortJointOperands RFPortRS2Bank CSRPortRS1Bank RFPortJointWindow RFPortJointActive
 RFPortJointHistory RFPortJointLastRead RFPortJointCycle RFPortJointDynamic RFPortIMC.
From NutFixed Require Import RFPortJointLoadReturn RFPortJointRetiredMDU RFPortJointIssuePayload RFPortJointSourceValues RFPortJointMisa RFPortJointAccess RFPortJointCSRForm RFPortJointProjection RFPortJointBus
 CSRPortReferenceAddress CSRPortThreeView CSRPortIRQPorts CSRPortOldBank CSRPortData CSRPortOpcode
 RFPortJointEnableOrigin RFPortJointWriteAtEX RFPortJointWBEnable RFPortForwardIssue
 RFPortJointCounterBalance RFPortJointCounterDUT RFPortJointCounterArithmetic RFPortJointCounterReference RFPortJointCounterEdges RFPortJointCSRRead RFPortCSRDUT RFPortCSRBinding FixedCSRAliases FixedCSRBank FixedCSRRaw FixedCSRMaskValue FixedCSRConstants FixedCSRAllowed RFPortProduct.
From NutProof Require DecoderMaskProjection.
From NutFixed Require Import FixedCSRPlain CSRPortPlainRead CSRPortReadSources CSRPortAnchors CSRPortPhysical CSRPortUniform
 CSRPortViews CSRPortGuardMasks CSRPortIRQFields CSRPortIRQExposure ForwardNodes.
From NutFixed Require Import RFPortJointCSRReturn RFPortJointIds RFPortJointIdentity RFPortJointStatusCarry
 EventReplayOld EventReplayPrivRead EventReplayPlainISA EventReplayDelegISA EventReplayGuardISA EventReplayIRQISA
 EventReplayCauseISA EventReplaySavedPC EventReplayFaultISA EventReplaySatpISA.
Module RFJointCSRHistory.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone RFJointCSRPorts.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation norm:=CSRPortData.CSRPortData.norm.
Local Notation choose:=RFJointCSRPorts.lookup.
Local Notation inspector:=RFJointCSRPorts.category.
Definition identity m:=match m with Vendor=>RFJointIdentity.Vendor | Architecture=>RFJointIdentity.Architecture
 | Implementation=>RFJointIdentity.Implementation | _=>RFJointIdentity.Hart end.
Definition fixed m past:=match m with
 | Ticks=>(RFJointCounterArithmetic.count RFJointCounterEdges.DCycle past,RFJointCounterReference.chronological true past)
 | Commits=>(RFJointCounterDUT.retired past,RFJointCounterReference.chronological false past)
 | _=>(zeros 64,zeros (width_m m)) end.
Definition irq b past:=(EventReplayIRQISA.processor b past,EventReplayIRQISA.reference b true past).
Definition mstatus past:=(RFJointStatusCarry.core past,RFJointStatusCarry.spec past).
Definition guard b past:=(EventReplayGuardISA.processor b past,EventReplayGuardISA.reference b true past).
Definition fault b past:=(EventReplayFaultISA.processor b past,EventReplayFaultISA.reference b true past).
Definition cause b past:=(EventReplayCauseISA.processor b past,EventReplayCauseISA.reference b true past).
Definition deleg b past:=(EventReplayDelegISA.processor b past,EventReplayDelegISA.reference b true past).
Definition replay c past:=match c with
 | Machine m=>fixed m past
 | Plain p=>(EventReplayPlainISA.processor p past,EventReplayPlainISA.reference p true past)
 | Uniform p=>match p with
 | CSRPortUniform.CSRPortUniform.USatp=>(EventReplaySatpISA.processor past,EventReplaySatpISA.reference true past)
 | CSRPortUniform.CSRPortUniform.USepc=>(EventReplaySavedPC.processor past,EventReplaySavedPC.reference true past)
 | CSRPortUniform.CSRPortUniform.UScause=>cause true past
 | CSRPortUniform.CSRPortUniform.UMcause=>cause false past
 | CSRPortUniform.CSRPortUniform.UMcounteren=>deleg EventReplayDelegHistory.Counter past
 | CSRPortUniform.CSRPortUniform.UMideleg=>deleg EventReplayDelegHistory.IntDeleg past
 | CSRPortUniform.CSRPortUniform.UMedeleg=>deleg EventReplayDelegHistory.ExcDeleg past
 | CSRPortUniform.CSRPortUniform.UMstatus=>mstatus past
 | CSRPortUniform.CSRPortUniform.UStval=>fault false past
 | CSRPortUniform.CSRPortUniform.UMtval=>fault true past end
 | View CSRPortViews.CSRPortViews.Sstatus=>mstatus past
 | View CSRPortViews.CSRPortViews.Sie=>irq false past
 | Guard CSRPortGuardMasks.CSRPortGuardMasks.EPC=>guard false past
 | Guard CSRPortGuardMasks.CSRPortGuardMasks.VEC=>guard true past
 | Interrupt CSRPortIRQFields.CSRPortIRQFields.ISA=>(EventReplayPrivRead.machine past,EventReplayPrivRead.reference past)
 | Interrupt CSRPortIRQFields.CSRPortIRQFields.MIE=>irq false past
 | Interrupt _=>irq true past end.
Definition registers c:=match c with
 | Machine m=>(id_d m,id_r m)
 | Plain p=>(CSRPortPlainRead.CSRPortPlainRead.register p,CSRPortAnchors.CSRPortAnchors.spec p)
 | _=>let row:=match c with
   | Uniform p=>CSRPortUniform.CSRPortUniform.row p | View p=>CSRPortViews.CSRPortViews.row p
   | Guard p=>CSRPortGuardMasks.CSRPortGuardMasks.row p
   | Interrupt p=>CSRPortIRQFields.CSRPortIRQFields.row p
   | _=>CSRPortPhysical.CSRPortPhysical.RSatp end in
  (CSRPortPhysical.CSRPortPhysical.register row,CSRPortPhysical.CSRPortPhysical.spec row) end.
Definition dview c word:=match c with
 | Machine _=>low 64 word
 | View p=>CSRPortViews.CSRPortViews.project p (norm word)
 | Interrupt p=>CSRPortIRQFields.CSRPortIRQFields.exposed p (norm word)
 | _=>norm word end.
Definition rview c word:=match c with
 | Machine m=>low 64 (low (width_m m) word)
 | View p=>CSRPortViews.CSRPortViews.project p (norm word)
 | Guard p=>low 64 (andB (norm word) (CSRPortGuardMasks.CSRPortGuardMasks.readable p))
 | Interrupt p=>CSRPortIRQFields.CSRPortIRQFields.project p (norm word)
 | _=>norm word end.

Definition processor c past:=dview c (replay c past).1.
Definition reference c past:=rview c (replay c past).2.
Lemma left_view c x:RFJointCSRPorts.left c x=dview c (Store.acc (registers c).1 x).
Proof. destruct c;reflexivity. Qed.
Lemma right_view c x:RFJointCSRPorts.right c x=rview c (Store.acc (registers c).2 x).
Proof. destruct c;reflexivity. Qed.
Local Notation cpu:=CSRPortOldBank.CSRPortOldBank.old.
Local Notation supplied:=RFJointCSRReturn.supplied.
Local Notation time_addr:=(from_nat 12 2817).
Definition from_d x past a:=match choose a with
 | Some c=>processor c past
 | None=>if a==time_addr then low 64 (Store.acc 76654%num x) else zeros 64 end.
Definition readmask a:=FixedCSRMaskValue.FixedCSRMaskValue.lookup a FixedCSRConstants.FixedCSRConstants.entries.
Definition only_reference:=filter (fun a=>~~RFJointCSRPorts.listed a) FixedCSRPresence.FixedCSRPresence.keys.
Definition masked a:=readmask a==zeros 64.
Lemma partition:
 size only_reference = 139 /\ size (filter masked only_reference) = 58 /\
 size (filter (fun a=>readmask a==ones 64) only_reference) = 81 /\
 all (fun a=>masked a || (readmask a==ones 64)) only_reference /\
 all (fun i=>masked (from_nat 12 (803+i)) && masked (from_nat 12 (2819+i))) (iota 0 29).
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition user (c:bool):=from_nat 12 (if c then 3072 else 3074).
Definition residual a y past:=
 if masked a then zeros 64 else
 if a==user true then low 64 (RFJointCounterReference.chronological true past) else
 if a==user false then low 64 (RFJointCounterReference.chronological false past) else supplied a y.
Lemma masked_zero a y:masked a -> supplied a y=zeros 64.
Proof.
 move=> /eqP Eq. unfold readmask in Eq.
 rewrite /supplied Eq DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have Z word:andB (low 64 word) (low 64 (zeros 64))=zeros 64.
 { have H:=andB0 (low 64 word). rewrite size_low in H. exact H. }
 exact (Z _).
Qed.
Lemma aliases c y:supplied (user c) y=low 64 (Store.acc (id_r (if c then Ticks else Commits)) y).
Proof.
 have Mask:readmask (user c)=ones 64 by destruct c;vm_compute;reflexivity.
 unfold readmask in Mask. rewrite /supplied Mask.
 have Same z:low 64 (andB (low 64 (low 64 z)) (ones 64))=low 64 z.
 { have Keep:=andB1 (low 64 z). rewrite size_low in Keep.
   by rewrite (low_low _ (leqnn 64)) Keep (low_low _ (leqnn 64)). }
 destruct c;exact (Same _).
Qed.
Definition from_r y past a:=match choose a with
 | Some c=>reference c past |None=>residual a y past end.
Definition observed a u w x older:=match choose a with
 | Some (Machine Ticks)=>RFJointCounterBalance.balance true older (w::x::older)
 | Some (Machine Commits)=>RFJointCounterBalance.balance false older (w::x::older)
 | Some c=>processor c older=reference c (w::x::older)
 | None=>residual a u (w::x::older)=zeros 64 end.
Import ForwardNodes.CSRRead RFPortCSRBinding.CSRBinding.
Lemma remaining_keys:all (fun a=>RFJointCSRPorts.listed a || (a==time_addr)) (map CSRDUT.code entries).
Proof. vm_compute;reflexivity. Qed.
Lemma off a:choose a=None -> (a==time_addr)=false ->a \notin map CSRDUT.code entries.
Proof.
 move=> Miss Time. apply/negP=> A.
 have Hit:=elimT allP remaining_keys a A.
 by rewrite /RFJointCSRPorts.listed Miss Time in Hit.
Qed.
Lemma timemask:hit 79400%num CSRPortPlainRead.CSRPortPlainRead.full.
Proof. vm_compute;reflexivity. Qed.
Lemma timer {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let s:=C.current_values st in cpu s time_addr=low 64 (Store.acc 76654%num s).
Proof.
 move=> s. have [_ M]:=read snap _ _ timemask Logic.eq_refl.
 change (Store.acc 79400%num s=ones 64) in M.
 change (zext 0 (low 64 (andB (zext 0 (Store.acc 76654%num s)) (zext 0 (Store.acc 79400%num s))))=low 64 (Store.acc 76654%num s)).
 rewrite M !zext0 DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have O:low 64 (ones 64)=ones 64 by reflexivity. rewrite O.
 have Keep:=andB1 (low 64 (Store.acc 76654%num s)). rewrite size_low in Keep. exact Keep.
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Variable start:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Section Current.
Variables (xs:seq C.sample) (final:C.circuit_state) (x:Store.t) (past:seq Store.t) (rest:seq C.sample).
Hypothesis Log:logged choices start xs final (x::past).
Hypothesis Cut:samples inputs=cat xs rest.
Lemma ids m:
 Store.acc (id_d m) x=(fixed m past).1 /\ Store.acc (id_r m) x=(fixed m past).2.
Proof.
 have [p [prev [i [v [Old [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Zero:=RFJointIds.current v (RFJointIds.history _ _ _ _ _ Old (RFJointIds.initialized _ _ _ Init)).
 destruct m.
 - exact (conj
   (Logic.eq_trans (RFJointCounterPins.previous _ _ _ _ _ _ _ RFJointCounterEdges.DCycle Init Log)
     (RFJointCounterArithmetic.counts _ _ _ _ _ _ RFJointCounterEdges.DCycle Init Old))
   (Logic.eq_trans (RFJointCounterPins.previous _ _ _ _ _ _ _ RFJointCounterEdges.RCycle Init Log)
     (RFJointCounterReference.actual _ _ _ _ _ _ true Init Old))).
 - exact (conj
   (Logic.eq_trans (RFJointCounterPins.previous _ _ _ _ _ _ _ RFJointCounterEdges.DInstret Init Log)
     (RFJointCounterDUT.actual _ _ _ _ _ _ Init Old))
   (Logic.eq_trans (RFJointCounterPins.previous _ _ _ _ _ _ _ RFJointCounterEdges.RInstret Init Log)
     (RFJointCounterReference.actual _ _ _ _ _ _ false Init Old))).
 - rewrite X. exact (conj (RFJointIdentity.dut_register _ RFJointIdentity.Vendor Zero)
                         (RFJointIdentity.ref_register _ RFJointIdentity.Vendor Zero)).
 - rewrite X. exact (conj (RFJointIdentity.dut_register _ RFJointIdentity.Architecture Zero)
                         (RFJointIdentity.ref_register _ RFJointIdentity.Architecture Zero)).
 - rewrite X. exact (conj (RFJointIdentity.dut_register _ RFJointIdentity.Implementation Zero)
                         (RFJointIdentity.ref_register _ RFJointIdentity.Implementation Zero)).
 - rewrite X. exact (conj (RFJointIdentity.dut_register _ RFJointIdentity.Hart Zero)
                         (RFJointIdentity.ref_register _ RFJointIdentity.Hart Zero)).
Qed.
Lemma banks c:
 Store.acc (registers c).1 x=(replay c past).1 /\ Store.acc (registers c).2 x=(replay c past).2.
Proof.
 destruct c as [m|p|p|p|p|p].
 - exact (ids m).
 - have E:=EventReplayOld.plain _ _ _ Run _ Init _ _ _ _ _ Log Cut p. destruct p;exact E.
 - destruct p.
   + exact (EventReplayOld.satp _ _ _ Run _ Init _ _ _ _ _ Log Cut ).
   + exact (EventReplayOld.saved _ _ _ Run _ Init _ _ _ _ _ Log Cut ).
   + exact (EventReplayOld.cause _ _ _ Run _ Init _ _ _ _ _ Log Cut true).
   + exact (EventReplayOld.cause _ _ _ Run _ Init _ _ _ _ _ Log Cut false).
   + exact (EventReplayOld.deleg _ _ _ Run _ Init _ _ _ _ _ Log Cut EventReplayDelegHistory.Counter).
   + exact (EventReplayOld.deleg _ _ _ Run _ Init _ _ _ _ _ Log Cut EventReplayDelegHistory.IntDeleg).
   + exact (EventReplayOld.deleg _ _ _ Run _ Init _ _ _ _ _ Log Cut EventReplayDelegHistory.ExcDeleg).
   + exact (EventReplayPrivRead.status _ _ _ Init _ _ _ _ Log ).
   + exact (EventReplayOld.fault _ _ _ Run _ Init _ _ _ _ _ Log Cut false).
   + exact (EventReplayOld.fault _ _ _ Run _ Init _ _ _ _ _ Log Cut true).
 - destruct p.
   + exact (EventReplayPrivRead.status _ _ _ Init _ _ _ _ Log ).
   + exact (EventReplayOld.irq _ _ _ Run _ Init _ _ _ _ _ Log Cut false).
 - destruct p.
   + exact (EventReplayOld.guard _ _ _ Run _ Init _ _ _ _ _ Log Cut false).
   + exact (EventReplayOld.guard _ _ _ Run _ Init _ _ _ _ _ Log Cut true).
 - destruct p.
   + exact (EventReplayPrivRead.misa _ _ _ Run _ Init _ _ _ _ _ Log Cut ).
   + exact (EventReplayOld.irq _ _ _ Run _ Init _ _ _ _ _ Log Cut false).
   + exact (EventReplayOld.irq _ _ _ Run _ Init _ _ _ _ _ Log Cut true).
   + exact (EventReplayOld.irq _ _ _ Run _ Init _ _ _ _ _ Log Cut true).
Qed.
Lemma views c:RFJointCSRPorts.left c x=processor c past /\ RFJointCSRPorts.right c x=reference c past.
Proof. have [D R0]:=banks c. exact (conj
   (Logic.eq_trans (left_view c x) (f_equal (dview c) D))
   (Logic.eq_trans (right_view c x) (f_equal (rview c) R0))). Qed.
Lemma unshared a:supplied a x=residual a x past.
Proof.
 rewrite /residual. case M:(masked a);first exact (masked_zero _ _ M).
 case T:(a==user true).
 - have Ref:=proj2 (ids Ticks).
   rewrite (elimT eqP T) aliases. exact (f_equal (low 64) Ref).
 case C0:(a==user false);last reflexivity.
 have Ref:=proj2 (ids Commits).
 rewrite (elimT eqP C0) aliases. exact (f_equal (low 64) Ref).
Qed.
Theorem cpu_at a:cpu x a=from_d x past a.
Proof.
 have [p [prev [i [v [_ [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 rewrite /from_d. case K:(choose a)=>[c|].
 - rewrite (RFJointCSRPorts.found _ _ K).
   have D:=proj1 (views c). rewrite X in D |- *.
   exact (Logic.eq_trans (RFJointCSRPorts.dut (RFStorage.snapshot v) c) D).
 case T:(a==time_addr).
 - rewrite (elimT eqP T) X. exact (timer (RFStorage.snapshot v)).
 by rewrite /cpu (CSRDUT.absent _ _ (off a K T)).
Qed.
Theorem supplied_at a:supplied a x=from_r x past a.
Proof.
 rewrite /from_r. case K:(choose a)=>[c|];last exact (unshared _).
 have [p [prev [i [v [_ [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have R0:=proj2 (views c). rewrite X in R0 |- *.
 have Snap:=RFStorage.snapshot v.
 rewrite (RFJointCSRPorts.found _ _ K).
 exact (Logic.eq_trans (Logic.eq_sym (RFJointCSRReturn.old_read Snap _))
   (Logic.eq_trans (RFJointCSRPorts.ref_value Snap c) R0)).
Qed.
End Current.
Lemma compare_values (a b c d:bits):a=c ->b=d ->(a=b <-> c=d).
Proof.
 intros A B. split.
 - exact (fun P=>Logic.eq_trans (Logic.eq_sym A) (Logic.eq_trans P B)).
 exact (fun P=>Logic.eq_trans A (Logic.eq_trans P (Logic.eq_sym B))).
Qed.
Section Pair.
Variables (xs:seq C.sample) (final:C.circuit_state) (u w x:Store.t) (older:seq Store.t) (rest:seq C.sample).
Hypothesis Log:logged choices start xs final (u::w::x::older).
Hypothesis Cut:samples inputs=cat xs rest.
Theorem observation a:RFJointCSRReturn.observed x a u w older <->observed a u w x older.
Proof.
 have [p [prev [i [v [Tail [_ [Full _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [prev0 [j [wv [Old [_ [Short _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have Prefix:samples inputs=cat q (j::i::rest) by rewrite Cut Full Short !cat_rcons.
 rewrite /RFJointCSRReturn.observed /observed. case K:(choose a)=>[c|];last exact (compare_values _ _ _ _ (unshared _ _ _ _ Log a) Logic.eq_refl).
 have D:=proj1 (views _ _ _ _ _ Old Prefix c).
 have R0:=proj2 (views _ _ _ _ _ Log Cut c).
 destruct c as [m|p0|p0|p0|p0|p0].
 - destruct m.
   + reflexivity.
   + reflexivity.
   + exact (compare_values _ _ _ _ D R0).
   + exact (compare_values _ _ _ _ D R0).
   + exact (compare_values _ _ _ _ D R0).
   + exact (compare_values _ _ _ _ D R0).
 - exact (compare_values _ _ _ _ D R0).
 - exact (compare_values _ _ _ _ D R0).
 - exact (compare_values _ _ _ _ D R0).
 - exact (compare_values _ _ _ _ D R0).
 exact (compare_values _ _ _ _ D R0).
Qed.
Theorem equivalent e:RFJointCSRReturn.paired e u w (x::older)=true ->
 (RFJointCSRReturn.needed e u w (x::older) <->observed (RFJointCSRReturn.ref_addr u) u w x older).
Proof. move=> Paired. rewrite /RFJointCSRReturn.needed Paired. exact (observation _). Qed.
End Pair.
End Run.
Definition audit:=(@partition,@masked_zero,@aliases,@unshared,@timer,@banks,@views,@cpu_at,@supplied_at,@observation,@equivalent).
Print Assumptions audit.
End RFJointCSRHistory.
