From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot TLBExecution
 RFPortRun RFPortObservation CSRPortLog MemoryDataHistory MemoryReportFlagStep MemoryReportFlagBoolean
 MemoryReportWidthHistory MemoryReportLatestHistory MemoryReportFullPacketHistory
 MemoryWidthCode MemoryWidthSignal ForwardNodes MemoryWidthOwner MemoryWidthHistory MemoryDataAddressRoute MemoryDataQueueDataRoute
 CheckerWiring MemoryReportStoreDataHistory MemoryDataAddressCapture. 
Module MemoryPayloadOrigin.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone ForwardNodes.CSRRead
 MemoryWidthCode MemoryWidthSignal MemoryDataHistory.MemoryDataHistory MemoryWidthOwner.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.

(* Preserve the unpadded register itself so that sign extension at the
   reporter uses bit 38, without a global assumption on initial contents. *)
Definition captured packet store :=
 Store.acc 9%num store = C.fit (Fuint 39) (Store.acc 103%num packet).
Lemma capture (read:bool) {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 MemoryDataHistory.MemoryDataHistory.issue read (lane_store view) -> captured (lane_store view) (C.next_registers (view_state view)).
Proof.
 move=> [Normal Source].
 have [Next _] := MemoryDataAddressCapture.MemoryDataAddressCapture.Capture.actual_payload_capture view Normal.
 destruct read.
 - change (is_zero (Store.acc 1835%num (lane_store view)) = false) in Source.
   rewrite Source in Next. unfold captured. exact Next.
 - change (is_zero (Store.acc 1835%num (lane_store view)) = true /\
   is_zero (Store.acc 1852%num (lane_store view)) = false) in Source.
   destruct Source as [NoRead Write]. rewrite NoRead Write in Next.
   unfold captured. exact Next.
Qed.
Lemma keep {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) packet :
 MemoryDataHistory.MemoryDataHistory.quiet (lane_store view) -> captured packet (lane_store view) ->
 captured packet (C.next_registers (view_state view)).
Proof.
 move=> [Normal [NoRead NoWrite]] Saved.
 have [Next _] := MemoryDataAddressCapture.MemoryDataAddressCapture.Capture.actual_payload_capture view Normal.
 rewrite NoRead NoWrite in Next.
 unfold captured in *. by rewrite Next Saved CheckerWiring.fitted_twice.
Qed.
Lemma carry {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) packet old :
 C.state_at [::] previous = Some old -> captured packet (C.next_registers old) -> captured packet (lane_store view).
Proof.
 move=> Root Saved.
 have Current := lane_current_carry view (MemoryDataAddressCapture.MemoryDataAddressCapture.Bindings.reg MemoryDataAddressCapture.MemoryDataAddressCapture.Bindings.Address) (MemoryDataAddressCapture.MemoryDataAddressCapture.Bindings.width MemoryDataAddressCapture.MemoryDataAddressCapture.Bindings.Address) (MemoryDataAddressCapture.MemoryDataAddressCapture.Bindings.clock MemoryDataAddressCapture.MemoryDataAddressCapture.Bindings.Address)
 (MemoryDataAddressCapture.MemoryDataAddressCapture.Bindings.decl_prefix MemoryDataAddressCapture.MemoryDataAddressCapture.Bindings.Address) (MemoryDataAddressCapture.MemoryDataAddressCapture.Bindings.decl_suffix MemoryDataAddressCapture.MemoryDataAddressCapture.Bindings.Address) old Root (MemoryDataAddressCapture.MemoryDataAddressCapture.Bindings.decl_split MemoryDataAddressCapture.MemoryDataAddressCapture.Bindings.Address)
 (MemoryDataAddressCapture.MemoryDataAddressCapture.Bindings.decl_after MemoryDataAddressCapture.MemoryDataAddressCapture.Bindings.Address) MemoryDataAddressCapture.MemoryDataAddressCapture.pending_frame.
 change (Store.acc 9%num (lane_store view) = Store.acc 9%num (C.next_registers old)) in Current.
 unfold captured in *. by rewrite Current.
Qed.
Theorem origin choices read init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall phase previous sample states (view:edge_view choices phase previous sample states),
 ProtocolRun.execute choices start xs previous ->
 Store.acc (MemoryReportFlagStep.MemoryReportFlagStep.reg read) (lane_store view) = [::true] ->
 exists packet, MemoryReportRequestHistory.MemoryReportRequestHistory.requested choices read start xs packet /\
 captured packet (lane_store view).
Proof.
 refine (MemoryReportRequestHistory.MemoryReportRequestHistory.origin choices read captured _ _ _ init start xs).
 - move=> phase previous sample states view Source. exact (capture read view Source).
 - move=> packet phase previous sample states view Quiet Saved. exact (keep view packet Quiet Saved).
 - move=> packet phase previous sample states view old Root Saved. exact (carry view packet old Root Saved).
Qed.
Definition paired read packet store :=
 captured packet store /\
 MemoryReportStoreDataHistory.MemoryReportStoreDataHistory.recorded read packet store.
Lemma paired_source choices read init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 forall phase previous sample states (v:edge_view choices phase previous sample states),
 ProtocolRun.execute choices start xs previous ->
 Store.acc (MemoryReportFlagStep.MemoryReportFlagStep.reg read) (lane_store v)=[::true] ->
 exists packet, MemoryReportLatestHistory.MemoryReportLatestHistory.latest choices read start xs previous packet /\
 paired read packet (lane_store v).
Proof.
 refine (MemoryReportLatestHistory.MemoryReportLatestHistory.origin choices read (paired read) _ _ _ init start xs).
 - move=> ph prev sample states v Source.
   exact (conj (capture read v Source) (MemoryReportStoreDataHistory.MemoryReportStoreDataHistory.capture read v Source)).
 - move=> q ph prev sample states v Quiet [A D].
   exact (conj (keep v q Quiet A) (MemoryReportStoreDataHistory.MemoryReportStoreDataHistory.keep read v q Quiet D)).
 move=> q ph prev sample states v old Root [A D].
 exact (conj (carry v q old Root A) (MemoryReportStoreDataHistory.MemoryReportStoreDataHistory.carry read v q old Root D)).
Qed.
Definition addr packet:=MemoryDataAddressRoute.MemoryDataAddressRoute.address_format
 (C.fit (Fuint 39) (Store.acc 103%num packet)).
Definition data packet:=C.fit (Fuint 64) (Store.acc 95%num packet).
Definition bundle (load:bool) packet store :=
 Store.acc (if load then 9052%num else 9044%num) store = addr packet /\
 (if load then True else Store.acc 9040%num store = data packet).
Section Run.
Variables (choices:F.invalid_choices) (init:C.sample) (start:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start.
Theorem latest load xs states packet:
 MemoryReportLatestHistory.MemoryReportLatestHistory.latest choices load start xs states packet ->
 exists stores,RFObservation.logged choices start xs states stores /\
 newest stores=Some packet.
Proof.
 move=> Found. induction Found as [prefix sample previous after v Trace Eval H|
    prefix sample previous after pkt v Found IH Eval Q].
 - have [st [_ [_ History]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
   have [past [Log _]]:=RFObservation.from_history _ _ _ _ _ History.
   exists (lane_store v::past). split.
   + exact (RFObservation.append _ _ _ _ _ _ _ _ Log Eval (view_root v)).
   have On: enabled (lane_store v) 1835%num || enabled (lane_store v) 1852%num.
   { move:H=>[_ Sel]. rewrite /enabled.
     destruct load; first by rewrite Sel.
     have [_ Wr]:=Sel. by rewrite Wr orbT. }
   cbn [newest]. by rewrite On.
 have [past [Log Code]]:=IH. exists (lane_store v::past). split.
 - exact (RFObservation.append _ _ _ _ _ _ _ _ Log Eval (view_root v)).
 have [_ [R W]]:=Q. cbn [newest]. by rewrite /enabled R W.
Qed.
Theorem value xs before sample st phase (v:edge_view choices phase before sample st) stores load q:
 RFObservation.logged choices start xs before stores ->
 response load (lane_store v) stores=Some q -> bundle load q (lane_store v).
Proof.
 move=> Log. rewrite /response.
 case E:(current load (lane_store v));last by discriminate.
 move=> Owner.
 have Trace:=MemoryWidthHistory.execute _ _ _ _ _ Log.
 have [b Word]:=MemoryReportFlagBoolean.MemoryReportFlagBoolean.current_bit choices load init start xs Init _ _ _ _ v Trace.
 have Flag:Store.acc (MemoryReportFlagStep.MemoryReportFlagStep.reg load) (lane_store v)=[::true].
 { destruct b;first exact Word.
   move/andP:E=>[_ Select]. destruct load.
   - change (Store.acc 13%num (lane_store v)=[::false]) in Word.
     change (~~is_zero (Store.acc 13%num (lane_store v))=true) in Select.
     rewrite Word in Select. discriminate Select.
   change (Store.acc 11%num (lane_store v)=[::false]) in Word.
   change (~~enabled (lane_store v) 13%num && enabled (lane_store v) 11%num=true) in Select.
   rewrite /enabled Word andbF in Select. discriminate Select. }
 have [pkt [Found [A D]]]:=paired_source choices load init start xs Init _ _ _ _ v Trace Flag.
 have [xs0 [Log0 Code]]:=latest load xs before pkt Found.
 have Same:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ Log Log0.
 rewrite -Same Owner in Code. injection Code as Eq. subst pkt.
 unfold captured in A. unfold bundle,addr,data.
 move/andP:E=>[Fire Mode]. have On:=negbTE Fire.
 destruct load.
 - split;last exact I.
   rewrite (MemoryDataAddressRoute.MemoryDataAddressRoute.active_load_address v On (negbTE Mode)).
   by rewrite A.
 move/andP:Mode=>[NoRead Write]. have Off:=negbFE (negbTE NoRead). have Wr:=negbTE Write.
 change (is_zero (Store.acc 13%num (lane_store v))=true) in Off.
 split.
 - rewrite (MemoryDataAddressRoute.MemoryDataAddressRoute.active_store_address v On Off Wr).
   by rewrite A.
 rewrite (MemoryDataQueueDataRoute.MemoryDataQueueDataRoute.active_report_data v On Off Wr).
 exact D.
Qed.
End Run.
Print Assumptions value.
End MemoryPayloadOrigin.
