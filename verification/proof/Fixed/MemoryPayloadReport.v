From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot TLBExecution
 ActualEdgeSnapshot RFPortObservation MemoryDataQueueMemory MemoryDataQueuePorts MemoryDataQueueEdge
 MemoryQueueOccupancyCone MemoryQueueOccupancyStep MemoryQueueRunHistory MemoryQueueOrigin
 MemoryQueueActualTransition MemoryQueuePayloadHistory MemoryQueuePayloadObservation MemoryDataBypass
 CheckerWiring CheckerRoutes MemoryWidthHistory MemoryWidthCode MemoryWidthSignal ForwardNodes MemoryWidthOwner MemoryWidthQueue MemoryPayloadOrigin
 MemoryDataQueueDataChecker MemoryDataQueueDataRAM MemoryDataAddressRoute.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot TLBExecution
 RFPortRun RFPortObservation CSRPortLog MemoryDataHistory MemoryReportFlagStep MemoryReportFlagBoolean
 MemoryReportWidthHistory MemoryReportLatestHistory MemoryReportFullPacketHistory
 MemoryWidthCode MemoryWidthSignal ForwardNodes MemoryWidthOwner MemoryWidthHistory MemoryDataAddressRoute MemoryDataQueueDataRoute
 CheckerWiring MemoryReportStoreDataHistory MemoryDataAddressCapture. 
From NutFixed Require Import MemoryPayloadQueue MemoryPayloadSilence.
From NutProof Require Import MscratchWriteOwnerZero.
Module MemoryPayloadReport.
Import MscratchWriteOwnerZero.MscratchWriteOwnerZero ForwardNodes.CSRRead MemoryWidthSignal MemoryPayloadSilence MemoryPayloadQueue.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone MemoryWidthCode MemoryWidthHistory
 MemoryDataQueueMemory.MemoryDataQueueMemory MemoryDataQueuePorts.MemoryDataQueuePorts.
Local Notation queue_full:=(MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.full).
Local Notation queue_event:=(MemoryQueueActualTransition.MemoryQueueActualTransition.event).
Local Notation next:=(MemoryQueueOrigin.MemoryQueueOrigin.next).
Local Notation push:=(MemoryQueueOrigin.MemoryQueueOrigin.push).
Local Notation active:=(ForwardNodes.CSRRead.enabled).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module
 MemoryQueueActualTransition.MemoryQueueActualTransition.event.
Import MemoryWidthOwner MemoryWidthQueue MemoryPayloadOrigin.
Definition payload f (packet:option Store.t):=if packet is Some q then MemoryPayloadQueue.source f q else zeros 64.
Lemma fixed f packet:C.fit (Fuint 64) (payload f packet)=payload f packet.
Proof. destruct packet;[apply fitted|reflexivity]. Qed.
Section Actual.
Variables (choices:F.invalid_choices) (init:C.sample) (start:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start.
Lemma responsive xs before sample st phase (v:edge_view choices phase before sample st) stores load:
 RFObservation.logged choices start xs before stores ->
 current load (lane_store v) -> exists q,response load (lane_store v) stores=Some q.
Proof.
 move=> Log E. rewrite /response E.
 have Trace:=MemoryWidthHistory.execute _ _ _ _ _ Log.
 have [b Word]:=MemoryReportFlagBoolean.MemoryReportFlagBoolean.current_bit choices load init start xs Init _ _ _ _ v Trace.
 have Flag:Store.acc (MemoryReportFlagStep.MemoryReportFlagStep.reg load) (lane_store v)=[::true].
 { destruct b;first exact Word.
   move/andP:E=>[_ Select]. destruct load.
   - change (Store.acc 13%num (lane_store v)=[::false]) in Word.
     change (~~is_zero (Store.acc 13%num (lane_store v))=true) in Select.
     rewrite Word in Select. discriminate Select.
   change (Store.acc 11%num (lane_store v)=[::false]) in Word.
   change (~~active (lane_store v) 13%num && active (lane_store v) 11%num=true) in Select.
   rewrite /active Word andbF in Select. discriminate Select. }
 have [pkt [Found [A D]]]:=paired_source choices load init start xs Init _ _ _ _ v Trace Flag.
 have [xs0 [Log0 Code]]:=MemoryPayloadOrigin.latest choices init start Init load xs before pkt Found.
 have Same:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ Log Log0.
 rewrite -Same in Code. exact (ex_intro _ pkt Code).
Qed.
Lemma input f xs before sample st phase (v:edge_view choices phase before sample st) stores:
 RFObservation.logged choices start xs before stores ->
 C.fit (Fuint 64) (Store.acc (feed f) (lane_store v))=
 payload f (response (direction f) (lane_store v) stores).
Proof.
 move=> Log. case E:(current (direction f) (lane_store v)).
 - have [q Own]:=responsive _ _ _ _ _ v _ _ Log E.
   have B:=MemoryPayloadOrigin.value choices init start Init _ _ _ _ _ v _ (direction f) q Log Own.
   by rewrite Own (extract_bundle f _ _ B) fitted.
 have Zero:is_zero (Store.acc (feed f) (lane_store v))=true.
 { destruct f;[exact (silent_load v E)|exact (silent_store v E)|exact (silent_data v E)]. }
 by rewrite /response E fit_uint_low (is_zero_zeros Zero) low_zeros.
Qed.
Theorem storage f xs final stores:
 RFObservation.logged choices start xs final stores ->
 forall st,C.state_at [::] final=Some st ->
 Store.acc (queue_full (is_load (lane f))) (C.next_registers st)=[::true] ->
 storage_slot f (C.next_memories st)=payload f (buffered (direction f) stores).
Proof.
 move=> Log. induction Log as [|p prev past i states root Log IH Eval At]; move=> st Root Full.
 - have [old [Here [_ Zero]]]:=MemoryQueueRunHistory.MemoryQueueRunHistory.initialized (is_load (lane f)) _ _ _ Init.
   rewrite Root in Here. have Same:=Some_inj Here. subst old. by rewrite Zero in Full.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root,At. have E:=Some_inj Root. have H:=Some_inj At. subst st root.
 have Trace:=MemoryWidthHistory.execute _ _ _ _ _ Log.
 have [old [filled [OldRoot [Saved _]]]]:=MemoryQueueRunHistory.MemoryQueueRunHistory.history
    choices (is_load (lane f)) init start p Init prev Trace.
 have Current:Store.acc (queue_full (is_load (lane f))) (lane_store v)=[::filled]
   by rewrite (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.current_carry v _ old OldRoot) Saved.
 rewrite (MemoryQueueActualTransition.MemoryQueueActualTransition.next_exact v _ filled Current) in Full.
 have Live:next filled (queue_event v (is_load (lane f)))=true:=congr1 (head false) Full.
 case T:(queue_event v (is_load (lane f)))=>[reset write pop] in Live.
 cbn [next] in Live. destruct reset; first discriminate.
 have Fire:=MemoryQueuePayloadHistory.MemoryQueuePayloadHistory.actual_fire v (lane f) write (f_equal push T).
 have Update:=update v Eval f write Fire.
 change (storage_slot f (C.next_memories (view_state v))=payload f
   (if active (lane_store v) (fire (lane f))
   then response (direction f) (lane_store v) past else buffered (direction f) past)).
 rewrite /active Fire Update. destruct write.
 - exact (input f _ _ _ _ _ v _ Log).
 destruct pop;first discriminate.
 change (filled=true) in Live.
 change (storage_slot f (previous_ram prev)=payload f (buffered (direction f) past)).
 rewrite /previous_ram OldRoot. exact (IH old OldRoot ltac:(by rewrite Saved Live)).
Qed.
Theorem selected f xs prev i states (v:edge_view choices (F.Cycle (size xs)) prev i states) past:
 RFObservation.logged choices start xs prev past ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] prev i false=Some states ->
 Store.acc (tap f) (lane_store v)=payload f (owner (direction f) (lane_store v::past)).
Proof.
 move=> Log Eval. cbn [owner]. rewrite /active.
 case E:(is_zero (Store.acc (empty (direction f)) (lane_store v))).
 - have Nonempty:=MemoryQueuePayloadObservation.MemoryQueuePayloadObservation.full_when_nonempty v (lane f) E.
   have Trace:=MemoryWidthHistory.execute _ _ _ _ _ Log.
   have [previous [filled [At [Saved _]]]]:=MemoryQueueRunHistory.MemoryQueueRunHistory.history
      choices (is_load (lane f)) init start xs Init prev Trace.
   have Cur:Store.acc (queue_full (is_load (lane f))) (lane_store v)=[::filled]
     by rewrite (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.current_carry v _ previous At) Saved.
   have Full:filled=true by destruct filled;[reflexivity|exact (False_rect _ (Nonempty Cur))].
   rewrite Full in Saved.
   have Contents:=storage f _ _ _ Log previous At Saved.
   by rewrite (old v Eval f E) /previous_ram At Contents fixed.
 rewrite (bypass v f E). exact (input f _ _ _ _ _ v _ Log).
Qed.
End Actual.
Print Assumptions selected.
End MemoryPayloadReport.
