From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CheckerSnapshot RFPortObservation TLBAddressRunScope TLBAddressQueueMemory TLBPairedQueue TLBWalkLink
 TLBReadMuxGeneral TLBAddressPath.
From NutFixed Require Import MemoryPayloadReceipt MemoryPayloadLevel TLBAddressCursor RFPortStorage.
From NutFixed Require Import RFPortJointWalkActive RFPortJointWalkRegister RFPortJointWalkWait
 RFPortJointWalkSelect RFPortJointBus RFPortProduct MemoryPayloadCountdown MemoryPayloadPortTag
 MemoryPayloadRetention MemoryPayloadAccepted.
From NutFixed Require Import MemoryPayloadTagHistory.
From NutFixed Require Import MemoryPayloadDescend MemoryPayloadOccupancy TLBAddressBuilders.
From NutFixed Require Import MemoryPayloadLatest MemoryPayloadLocal MemoryPayloadBus
 MemoryPayloadConflict MemoryPayloadReference TLBAddressFields MemoryPayloadOutside.
From NutFixed Require Import MemoryPayloadHistory MemoryPayloadGeneration MemoryPayloadWalk MemoryPayloadWalkStep RFPortJointBusyHistory RFPortJointHitPins RFPortJointWindow MemoryPayloadRoute ResetExecution CheckerWiring.
From NutFixed Require Import TLBWalkSource MemoryPayloadAbsent MemoryPayloadExternal.
From NutFixed Require Import MemoryPayloadIssued MemoryPayloadObserved.
Module MemoryPayloadPrior.
Import TLBAddressQueueMemory.TLBAddressQueueMemory ActualFlatEdgeView ActualRegisterLane
 CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples MemoryPayloadReceipt.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation tag:=MemoryPayloadCountdown.tag.
Local Notation depth:=MemoryPayloadReference.n.
Local Notation vpn:=TLBAddressFields.vpn_index.
Local Notation starts:=TLBAddressPath.start.
Local Notation input:=MemoryPayloadRoute.replay.
Local Notation captured:=MemoryPayloadIssued.captured.
Local Notation operands:=MemoryPayloadIssued.operands.
Section Trace.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (initial:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Clear:RFJointBusyHistory.no_abort choices inputs initial.
Lemma older prefix r old:
 forall xs states rest,RFObservation.logged choices initial xs states (prefix++r::old) ->
 samples inputs=xs++rest -> MemoryPayloadWalkStep.visible r ->
 captured old /\ MemoryPayloadWalk.address r=operands old.
Proof.
 elim:prefix=>[|x tail IH] xs states rest Log Full Live.
 - exact (MemoryPayloadIssued.actual choices inputs initial Init Along Clear _ _ _ _ _ Log Full Live).
 have [q [before [j [v [Earlier [_ [Eq _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Split:samples inputs=q++j::rest by rewrite Full Eq -cats1 -catA.
 exact (IH _ _ _ Earlier Split Live).
Qed.
Variables (root va:bits) (l:level) (ref:Store.t) (past:seq Store.t) (satp:seq Store.t->bits).
Local Notation ppn:=(MemoryPayloadObserved.page root l ref past).
Definition source dropped:Prop:=
 exists y previous r old,TLBWalkLink.written l dropped=Some(y,previous) /\
 scan update previous=Some(r,old) /\ tag r=MemoryPayloadPortTag.page l /\
 captured old /\
 let origin:=if starts r then satp old else input old in
 (low 20 (TLBAddressFields.ppn (starts r) origin)=low 20 ppn /\ high 24 ppn=zeros 24) /\
 vpn (depth l) (operands old)=vpn (depth l) va.
Theorem actual xs states prefix dropped:
 RFObservation.logged choices initial xs states (prefix++dropped) ->
 (forall r,List.In r (prefix++dropped) -> update r -> MemoryPayloadWalkStep.visible r) ->
 forall rest,samples inputs=xs++rest ->
 (MemoryPayloadObserved.past_source root va l ref past satp dropped <->source dropped).
Proof.
 move=> Log All rest Split.
 have Data:forall y prev r old,TLBWalkLink.written l dropped=Some(y,prev) ->
    scan update prev=Some(r,old) ->captured old /\ MemoryPayloadWalk.address r=operands old.
 { move=> y prev r old W Hit. rewrite as_scan in W.
   have [Cut _]:=cut _ _ _ _ W. have [E Fire]:=cut _ _ _ _ Hit.
   pose front:=prefix++offset (TLBPairedQueue.accepted l) dropped++y::offset update prev.
   have Whole:prefix++dropped=front++r::old.
   { rewrite /front -!catA.
     exact (f_equal (cat prefix) (Logic.eq_trans Cut
       (f_equal (fun t=>offset (TLBPairedQueue.accepted l) dropped++y::t) E))). }
   have P:=Log. rewrite Whole in P.
   have In:List.In r (prefix++dropped).
   { rewrite Whole. apply List.in_or_app. by right;left. }
   exact (older front _ _ _ _ _ P Split (All _ In Fire)). }
 split.
 - move=> [y [prev [r [old [W [Hit [Tag Same]]]]]]]. have [K VA]:=Data _ _ _ _ W Hit.
   exists y,prev,r,old. refine (conj W (conj Hit (conj Tag (conj K _)))). by rewrite -VA.
 move=> [y [prev [r [old [W [Hit [Tag [_ Same]]]]]]]]. have [_ VA]:=Data _ _ _ _ W Hit.
 exists y,prev,r,old. refine (conj W (conj Hit (conj Tag _))). by rewrite VA.
Qed.
End Trace.
Print Assumptions actual.
End MemoryPayloadPrior.
