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
Module MemoryPayloadLatest.
Import TLBAddressQueueMemory.TLBAddressQueueMemory ActualFlatEdgeView ActualRegisterLane
 CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples MemoryPayloadReceipt.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation launch:=TLBWalkLink.launch.
Local Notation tag:=MemoryPayloadCountdown.tag.
Local Notation starts:=TLBAddressPath.start.
Local Notation accepted:=TLBPairedQueue.accepted.
Local Notation written:=TLBWalkLink.written.
Definition between l ref xs y earlier:=gap l ref xs y++offset update earlier.
Definition newer p window:Prop:=
 exists z later,written p window=Some(z,later) /\ has starts later=true.
Lemma found p window:has (accepted p) window ->
 exists z later,written p window=Some(z,later).
Proof.
 elim:window=>[|x xs IH];first discriminate.
 cbn [has TLBWalkLink.written]. case H:(accepted p x);last exact IH.
 move=> _. by exists x,xs.
Qed.
Section History.
Variables (choices:F.invalid_choices) (init:C.sample) (initial:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial.
Lemma after xs prev prefix rest:
 RFObservation.logged choices initial xs prev (prefix++rest) ->
 exists ys before,RFObservation.logged choices initial ys before rest.
Proof.
 revert xs prev. induction prefix as [|x tail IH];move=> xs prev Log;cbn [cat] in Log.
 - by exists xs,prev.
 have [q [a [i [v [Old _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log. exact (IH _ _ Old).
Qed.
Theorem changed xs prev ref span past l y earlier r tail p:
 RFObservation.logged choices initial xs prev (ref::span++past) ->
 TLBWalkLink.witness l ref span=Some(y,earlier) ->
 scan update earlier=Some(r,tail) ->
 parent l=Some p ->starts r=false ->accepted p r ->
 has (accepted p) (between l ref span y earlier) ->
 newer p (between l ref span y earlier).
Proof.
 move=> Log W Scan Child NotRoot Taken Changed.
 have [Cut _]:=witnessed _ _ _ _ _ W.
 have [Eq Act]:=MemoryPayloadReceipt.cut _ _ _ _ Scan.
 have Launch:launch (r::tail++past)=Some r.
 { cbn [TLBWalkLink.launch]. unfold update in Act. by rewrite Act. }
 have Split:span++past=(between l ref span y earlier)++(r::tail++past).
 { unfold between. rewrite {1}Cut -catA -catA. apply (f_equal (cat (gap l ref span y))).
   by rewrite {1}Eq -catA. }
 rewrite Split in Log.
 have [z [later Pick]]:=found _ _ Changed.
 exists z,later. split;first exact Pick.
 case Fresh:(has starts later);first reflexivity.
 rewrite as_scan in Pick.
 have [Slice Fire]:=cut _ _ _ _ Pick.
 rewrite {1}Slice -catA in Log.
 have [ys [before Along]]:=after _ _ (ref::offset (accepted p) (between l ref span y earlier))
    (z::later++r::tail++past) Log.
 have [bound [Old Word]]:=MemoryPayloadTagHistory.accepted choices _ initial Init
    _ _ [::] z (later++r::tail++past) p Along Fire.
 have [q [a [i [v [Prior _]]]]]:=RFProduct.peel _ _ _ _ _ _ Along.
 have [_ Valid]:=MemoryPayloadRetention.history choices _ initial _ _ _ Init Prior.
 have Sub:MemoryPayloadDescend.below p (tag r).
 { refine (MemoryPayloadDescend.classified l p r Child _ Act NotRoot Taken).
   apply Valid. apply MemoryPayloadRetention.in_tail. by left. }
 have [_ [other [Last Below]]]:=MemoryPayloadDescend.strip choices _ initial Init
    p _ _ _ Launch Sub Fresh _ _ Prior.
 rewrite Old in Last. injection Last as Same. subst other.
 exact (False_rect _ (MemoryPayloadDescend.distinct _ _ Below Word)).
Qed.
End History.
Print Assumptions changed.
End MemoryPayloadLatest.
