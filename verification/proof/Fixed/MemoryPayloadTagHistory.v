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
Module MemoryPayloadTagHistory.
Local Notation tag:=MemoryPayloadCountdown.tag.
Local Notation lev:=TLBAddressCursor.Level.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation launch:=TLBWalkLink.launch.
Definition pending s:=RFJointWalkActive.in_walk (Store.acc 4298%num s).
Lemma pair_bits (v:bits) : size v = 2 -> exists a b,v=[::a;b].
Proof.
 case:v=>[|a [|b [|c t]]] Q;try discriminate.
 exists a,b. reflexivity.
Qed.
Lemma tag_bits r:exists a b,tag r=[::a;b] /\ (a||b).
Proof.
 unfold MemoryPayloadCountdown.tag.
 case:(TLBAddressPath.start r).
 - exists true,true. exact (conj Logic.eq_refl Logic.eq_refl).
 case:(TLBAddressPath.bit r 5171%num).
 - exists false,true. exact (conj Logic.eq_refl Logic.eq_refl).
 exists true,false. exact (conj Logic.eq_refl Logic.eq_refl).
Qed.
Section Trace.
Variables (choices:F.invalid_choices) (init:C.sample) (initial:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial.
Lemma carry {phase prev i states phase' j final}
 (v:edge_view choices phase prev i states) (w:edge_view choices phase' states j final) b :
 is_zero (Store.acc 3623%num (lane_store v))=true ->
 @MemoryPayloadLevel.holds (view_state v) (view_types v) 4295%num b ->
 Store.acc 4296%num (lane_store w)=b.
Proof.
 move=> Warm [Ty [Eq W]].
 have H:=TLBAddressCursor.carry w lev _ (view_root v).
 rewrite (TLBAddressCursor.next v lev) /TLBAddressCursor.body
   /TLBAddressCursor.width /TLBAddressCursor.reg
   ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux
   !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Warm in H.
 cbn [LoFirrtl.type_of_fexpr] in H. rewrite Ty Eq in H.
 change (Store.acc 4296%num (lane_store w)=
     C.fit (Fuint 2) (zext 0 b)) in H.
 by rewrite H zext0 (fit_at_width _ _ W).
Qed.
Theorem active xs prev past:RFObservation.logged choices initial xs prev past ->
 forall phase sample states (w:edge_view choices phase prev sample states),
 pending (lane_store w) ->
 exists r,launch past=Some r /\ Store.acc 4296%num (lane_store w)=tag r.
Proof.
 move=> Log. induction Log as [|p prev tail i final st Old IH Eval Root];move=> ph j n w Busy.
 - have [old [At [_ Cold]]]:=RFJointWalkRegister.initialized choices _ _ Init.
   unfold pending,RFJointWalkActive.in_walk in Busy.
   rewrite (RFJointWalkRegister.current_carry w _ At) Cold in Busy.
   by case:Busy;discriminate.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. injection Root as Eq. subst st.
 have Snap:=RFStorage.snapshot v.
 unfold pending in Busy.
 rewrite (RFJointWalkRegister.current_carry w _ (view_root v))
     (RFJointWalkRegister.next_value v (RFJointWalkSelect.t4297 Snap)) in Busy.
 case On:(is_zero (Store.acc 3623%num (lane_store v))) in Busy;last by case:Busy;discriminate.
 have Trace:=RFJointBus.execution _ _ _ _ _ Old.
 have Width:=RFJointWalkWait.width choices _ initial p _ _ _ _ v Init Trace.
 have [First|[Running _]]:=RFJointWalkActive.previous Snap Width Busy.
 - have Launch:=MemoryPayloadCountdown.first Snap First Busy.
   have [[old' [At' W]] _]:=MemoryPayloadRetention.history choices _ initial _ _ _ Init Old.
   have SZ:size (Store.acc 4296%num (lane_store v)) = 2
     by rewrite (TLBAddressCursor.carry v lev old' At').
   have [a [b Level]]:=pair_bits _ SZ.
   exists (lane_store v). cbn [TLBWalkLink.launch]. rewrite Launch.
   split;first reflexivity.
   have H:=MemoryPayloadCountdown.equation Snap a b Level.
   rewrite Launch in H. unfold MemoryPayloadCountdown.tag. rewrite Launch.
   exact (carry v w _ On H).
 have [r [Run Value]]:=IH _ _ _ v Running.
 have [a [b [V Pos]]]:=tag_bits r. rewrite V in Value.
 have H:=MemoryPayloadCountdown.forward Snap a b Value Pos Busy.
 have J:=carry v w _ On H.
 cbn [TLBWalkLink.launch].
 case Up:(TLBAddressPath.start (lane_store v)||TLBAddressPath.advance (lane_store v)) in J *.
 - exists (lane_store v). exact (conj Logic.eq_refl J).
 exists r. split;first exact Run. exact (Logic.eq_trans J (Logic.eq_sym V)).
Qed.

Theorem accepted xs prev span y past l:
 RFObservation.logged choices initial xs prev (span++y::past) ->
 TLBPairedQueue.accepted l y ->
 exists r,launch past=Some r /\ tag r=MemoryPayloadPortTag.page l.
Proof.
 move=> Log Acc. revert xs prev Log.
 induction span as [|x t IH];move=> xs prev Log;cbn [cat] in Log.
 - have [p [a [i [v [Old [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   subst y.
   have Trace:=RFJointBus.execution _ _ _ _ _ Old.
   have Width:=RFJointWalkWait.width choices _ initial p _ _ _ _ v Init Trace.
   have Snap:=RFStorage.snapshot v.
   have /andP[/andP[_ Wait] _]:=MemoryPayloadAccepted.from_queue Snap l Acc.
   have [r [Source Value]]:=active _ _ _ Old _ _ _ v (or_intror
      (RFJointWalkSelect.detects5059 Snap Width (negbTE Wait))).
   exists r. split;first exact Source.
   have [a' [b' [E _]]]:=tag_bits r. rewrite E. rewrite E in Value.
   exact (MemoryPayloadPortTag.accepted Snap l _ _ Value Acc).
 have [p [a [i [v [Old [_ _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 exact (IH p a Old).
Qed.
Import MemoryPayloadReceipt.
Lemma extend f span y tail:
 scan f span=Some(y,tail) ->
 forall older,scan f (span++older)=Some(y,tail++older).
Proof.
 elim:span=>[|x xs IH];first discriminate.
 cbn [scan cat]. case:(f x);last exact IH.
 by move=> [<- <-] older.
Qed.
Theorem bound xs prev ref span past l y earlier r tail:
 RFObservation.logged choices initial xs prev (ref::span++past) ->
 TLBPairedQueue.empty l ref=false ->
 TLBWalkLink.witness l ref span=Some(y,earlier) ->
 scan update earlier=Some(r,tail) ->
 tag r=MemoryPayloadPortTag.page l.
Proof.
 move=> Log Full W Hit.
 rewrite /TLBWalkLink.witness Full as_scan in W.
 have [Cut Fires]:=MemoryPayloadReceipt.cut _ _ _ _ W.
 have Owner:=MemoryPayloadReceipt.launched _ _ _ (extend _ _ _ _ Hit past).
 rewrite Cut -catA in Log.
 have [found [Start Value]]:=accepted _ _ (ref::offset (TLBPairedQueue.accepted l) span)
    y (earlier++past) l Log Fires.
 rewrite Owner in Start. injection Start as Eq. by subst found.
Qed.
End Trace.

Print Assumptions bound.
End MemoryPayloadTagHistory.
