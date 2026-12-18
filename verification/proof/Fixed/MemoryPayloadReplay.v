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
From NutFixed Require Import MemoryPayloadPrior.
Module MemoryPayloadReplay.
Import TLBAddressQueueMemory.TLBAddressQueueMemory ActualFlatEdgeView ActualRegisterLane
 CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples MemoryPayloadReceipt.
Local Opaque lo_module_0_stmts C.pending C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation depth:=MemoryPayloadReference.n.
Local Notation tier:=MemoryPayloadConflict.tier.
Local Notation vpn:=TLBAddressFields.vpn_index.
Local Notation starts:=TLBAddressPath.start.
Local Notation input:=MemoryPayloadRoute.replay.
Local Notation captured:=MemoryPayloadIssued.captured.
Local Notation operands:=MemoryPayloadIssued.operands.
Local Notation witness:=TLBWalkLink.witness.
Local Notation launch:=TLBWalkLink.launch.
Local Notation pick:=MemoryPayloadReference.arm.
Local Notation missing:=MemoryPayloadAbsent.no_response.
Local Notation boundary:=TLBAddressRunScope.boundary.
Local Notation check:=TLBAddressRunScope.check.
Section Source.
Variables (satp:seq Store.t->bits) (root:bits) (l:level) (ref:Store.t) (past:seq Store.t).
Local Notation ppn:=(MemoryPayloadObserved.page root l ref past).
Definition blank va:=ppn=zeros 44 /\ vpn (depth l) va=zeros 9.
Definition accept va r old:Prop:=
 let value:=if starts r then satp old else input old in
 captured old /\
 (low 20 (TLBAddressFields.ppn (starts r) value)=low 20 ppn /\ high 24 ppn=zeros 24) /\
 vpn (tier r) (operands old)=vpn (depth l) va.
Definition source va:Prop:=
 if missing l ref then blank va else
 match witness l ref past with
 |None=>blank va
 |Some(_,earlier)=>match scan update earlier with
   |None=>blank va
   |Some(r,older)=>accept va r older end end.
End Source.
Section History.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (initial:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Clear:RFJointBusyHistory.no_abort choices inputs initial.
Variable satp:seq Store.t->bits.
Hypothesis Core:forall p st r old,RFObservation.logged choices initial p st (r::old) ->
 Store.acc 3603%num r=satp old.
Context {phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Variables (xs:seq C.sample) (past:seq Store.t) (rest:seq C.sample).
Hypothesis Log:RFObservation.logged choices initial xs states (s::past).
Hypothesis Split:samples inputs=xs++rest.
Hypothesis All:forall r,List.In r (s::past) ->update r ->MemoryPayloadWalkStep.visible r.
Hypothesis Miss:forall r,List.In r (s::past) ->TLBReadMuxGeneral.TLBReadMuxGeneral.selected r=true ->
 TLBAddressPath.bit r 4947%num=false.
Variables (l:level) (root:bits) (a:VarOrder.T).
Hypothesis Root:Store.acc 21029%num s=root.
Hypothesis Arm:pick l s=Some a.
Local Notation va:=(Store.acc a s).
Lemma page:MemoryPayloadReference.page l s=MemoryPayloadObserved.page root l s past.
Proof. exact (MemoryPayloadObserved.projected choices _ initial xs states s past Init Log root Root l). Qed.
Local Opaque MemoryPayloadReference.arm MemoryPayloadReference.page MemoryPayloadObserved.page MemoryPayloadIssued.operands MemoryPayloadRoute.replay MemoryPayloadIssued.captured TLBAddressFields.vpn_index.
Lemma none:MemoryPayloadAbsent.blank l s <->blank root l s past va.
Proof. exact (proj1 (MemoryPayloadObserved.reduce root va l s past a Arm Logic.eq_refl Root page)). Qed.
Lemma chosen y prev r old:witness l s past=Some(y,prev) ->scan update prev=Some(r,old) ->
 (MemoryPayloadConflict.coincidence l s r <->accept satp root l s past va r old).
Proof.
 move=> W Hit. have [Cut _]:=witnessed _ _ _ _ _ W. have [E Fire]:=cut _ _ _ _ Hit.
 pose front:=s::gap l s past y++offset update prev.
 have Whole:s::past=front++r::old.
 { change (s::past=s::((gap l s past y++offset update prev)++r::old)). rewrite -catA. exact (f_equal (cons s) (Logic.eq_trans Cut (f_equal (cat (gap l s past y)) E))). }
 have P:=Log. rewrite Whole in P.
 have [q [st0 Earlier]]:=MemoryPayloadLatest.after choices initial xs states front (r::old) P.
 have In:List.In r (s::past).
 { rewrite Whole. apply List.in_or_app. by right;left. }
 have [Captured Addr]:=MemoryPayloadPrior.older choices inputs initial Init Along Clear front _ _ _ _ _ P Split (All _ In Fire).
 have VA:=MemoryPayloadGeneration.virtual choices inputs initial Init Along Clear _ _ _ Log _ Split _ In (All _ In Fire).
 have K:tier r = 2 \/ tier r = 1 \/ tier r = 0.
 { unfold MemoryPayloadConflict.tier. case:(starts r);first by left.
   right. by case:(TLBAddressPath.bit r 5171%num);[left|right]. }
 have VPN:vpn (tier r) (Store.acc 3621%num r)=vpn (tier r) (operands old).
 { by rewrite VA Addr -!(TLBAddressFields.displaced _ _ K) CheckerWiring.fitted_twice. }
 rewrite /MemoryPayloadConflict.coincidence /MemoryPayloadConflict.page_input Arm page VPN
   (Core _ _ _ _ Earlier) (MemoryPayloadRoute.received choices _ initial _ _ _ _ Init Earlier).
 unfold accept. split;[move=> H;exact (conj Captured H)|move=> [_ H];exact H].
Qed.
Theorem exact_source:CheckerRows.CheckerRows.enabled (check l) choices phase st ->
 (boundary l (s::past) s <->source satp root l s past va).
Proof.
 move=> On. unfold source.
 case Absent:(missing l s).
 - exact (iff_trans (MemoryPayloadAbsent.absent snap _ _ On Absent) none).
 refine (iff_trans (MemoryPayloadConflict.residual snap initial xs l past On Log Miss Absent) _).
 unfold MemoryPayloadConflict.previous. case W:(witness l s past)=>[[y prev]|];last exact none.
 case Hit:(scan update prev)=>[[r old]|].
 - rewrite (launched _ _ _ Hit). exact (chosen _ _ _ _ W Hit).
 case Launch:(launch prev)=>[r|];last exact none.
 have [old Present]:=MemoryPayloadHistory.scanned _ _ Launch. by rewrite Hit in Present.
Qed.
End History.
Print Assumptions exact_source.
End MemoryPayloadReplay.
