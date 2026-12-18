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
From NutFixed Require Import MemoryPayloadPrior MemoryPayloadReplay.
Module MemoryPayloadDifference.
Import TLBAddressQueueMemory.TLBAddressQueueMemory ActualFlatEdgeView ActualRegisterLane
 CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples MemoryPayloadReceipt.
Local Opaque lo_module_0_stmts C.pending C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation depth:=MemoryPayloadReference.n.
Local Notation tier:=MemoryPayloadConflict.tier.
Local Notation vpn:=TLBAddressFields.vpn_index.
Local Notation starts:=TLBAddressPath.start.
Local Notation input:=MemoryPayloadRoute.replay.
Local Notation operands:=MemoryPayloadIssued.operands.
Local Notation witness:=TLBWalkLink.witness.
Local Notation missing:=MemoryPayloadAbsent.no_response.
Section Source.
Variables (satp:seq Store.t->bits) (root:bits) (l:level) (ref:Store.t) (past:seq Store.t) (va:bits).
Local Notation ppn:=(MemoryPayloadObserved.page root l ref past).
Local Notation index:=(vpn (depth l) va).
Definition silent:=(ppn!=zeros 44) || (index!=zeros 9).
Definition mismatched r older:=
 let value:=if starts r then satp older else input older in
 [|| low 20 (TLBAddressFields.ppn (starts r) value)!=low 20 ppn,
     high 24 ppn!=zeros 24 | vpn (tier r) (operands older)!=index].
Definition difference:=
 if missing l ref then silent else
 match witness l ref past with
 |None=>silent
 |Some(_,earlier)=>match scan update earlier with
   |None=>silent
   |Some(r,older)=>mismatched r older end end.
Lemma equal (a b:bits):(a!=b)=false <->a=b.
Proof.
 split;last by move=> ->;rewrite eqxx.
 move=> H. case E:(a==b) in H;[exact (eqP E)|discriminate H].
Qed.
Lemma no_word:silent=false <->MemoryPayloadReplay.blank root l ref past va.
Proof.
 unfold silent,MemoryPayloadReplay.blank.
 split.
 - move=> H. have [A B]:=proj1 (Bool.orb_false_iff _ _) H.
   exact (conj (proj1 (equal _ _) A) (proj1 (equal _ _) B)).
 move=> [A B]. apply (proj2 (Bool.orb_false_iff _ _)).
 exact (conj (proj2 (equal _ _) A) (proj2 (equal _ _) B)).
Qed.
Lemma some r older:MemoryPayloadIssued.captured older ->
 (mismatched r older=false <->MemoryPayloadReplay.accept satp root l ref past va r older).
Proof.
 move=> Got. unfold mismatched,MemoryPayloadReplay.accept.
 split.
 - move=> H. have [A R]:=proj1 (Bool.orb_false_iff _ _) H.
   have [B D]:=proj1 (Bool.orb_false_iff _ _) R.
   exact (conj Got (conj (conj (proj1 (equal _ _) A) (proj1 (equal _ _) B)) (proj1 (equal _ _) D))).
 move=> [_ [[A B] D]]. apply (proj2 (Bool.orb_false_iff _ _)).
 split;first exact (proj2 (equal _ _) A).
 apply (proj2 (Bool.orb_false_iff _ _)).
 exact (conj (proj2 (equal _ _) B) (proj2 (equal _ _) D)).
Qed.
Section History.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (initial:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Clear:RFJointBusyHistory.no_abort choices inputs initial.
Theorem exact_fields xs states rest:
 RFObservation.logged choices initial xs states (ref::past) ->
 samples inputs=xs++rest ->
 (forall r,List.In r (ref::past) ->update r ->MemoryPayloadWalkStep.visible r) ->
 (difference=false <->MemoryPayloadReplay.source satp root l ref past va).
Proof.
 move=> Log Split All.
 unfold difference,MemoryPayloadReplay.source. case:(missing l ref);first exact no_word.
 case W:(witness l ref past)=>[[y prev]|];last exact no_word.
 case Hit:(scan update prev)=>[[r older]|];last exact no_word.
 have [Cut _]:=witnessed _ _ _ _ _ W. have [E Fire]:=cut _ _ _ _ Hit.
 pose front:=ref::gap l ref past y++offset update prev.
 have Whole:ref::past=front++r::older.
 { change (ref::past=ref::((gap l ref past y++offset update prev)++r::older)). rewrite -catA.
   exact (f_equal (cons ref) (Logic.eq_trans Cut (f_equal (cat (gap l ref past y)) E))). }
 have In:List.In r (ref::past).
 { rewrite Whole. apply List.in_or_app. by right;left. }
 have Seen:=All _ In Fire. rewrite Whole in Log.
 exact (some r older (proj1 (MemoryPayloadPrior.older choices inputs initial Init Along Clear front _ _ _ _ _ Log Split Seen))).
Qed.
End History.
End Source.
Print Assumptions exact_fields.
End MemoryPayloadDifference.
