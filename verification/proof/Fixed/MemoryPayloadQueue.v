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
Module MemoryPayloadQueue.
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
Inductive item:=LoadLocation|StoreLocation|StoreValue.
Definition direction f:=if f is LoadLocation then true else false.
Definition storage_slot f:=match f with
 |LoadLocation=>cell LoadAddress
 |StoreLocation=>cell StoreAddress
 |StoreValue=>MemoryDataQueueDataRAM.MemoryDataQueueDataRAM.cell end.
Definition feed f:=match f with
 |LoadLocation=>9052%num|StoreLocation=>9044%num|StoreValue=>9040%num end.
Definition tap f:=match f with
 |LoadLocation=>left_source route_load_addr
 |StoreLocation=>left_source route_store_addr
 |StoreValue=>10681%num end.
Definition source f:=if f is StoreValue then MemoryPayloadOrigin.data else MemoryPayloadOrigin.addr.
Definition lane f:=port (direction f).
Lemma fitted f packet:C.fit (Fuint 64) (source f packet)=source f packet.
Proof. destruct f;apply CheckerWiring.fitted_twice. Qed.
Lemma extract_bundle f packet s:bundle (direction f) packet s -> Store.acc (feed f) s=source f packet.
Proof. destruct f;move=> [A D];[exact A|exact A|exact D]. Qed.
Section Edge.
Context {choices ph prev i states} (v:edge_view choices ph prev i states)
 (Eval:R.eval_module choices ph 1 [::lo_module_0] 0%num [::] prev i false=Some states).
Local Notation s:=(lane_store v).
Lemma update f bit:
 Store.acc (fire (lane f)) s=[::bit] ->
 storage_slot f (C.next_memories (view_state v))=
 (if bit then C.fit (Fuint 64) (Store.acc (feed f) s)
  else storage_slot f (previous_ram prev)).
Proof.
 destruct f;move=> Fire.
 - exact (MemoryDataQueueEdge.MemoryDataQueueEdge.update v Eval LoadAddress bit Fire).
 - exact (MemoryDataQueueEdge.MemoryDataQueueEdge.update v Eval StoreAddress bit Fire).
 exact (MemoryDataQueueDataRAM.MemoryDataQueueDataRAM.update v Eval bit Fire).
Qed.
Lemma old f:is_zero (Store.acc (empty (direction f)) s)=true ->
 Store.acc (tap f) s=C.fit (Fuint 64) (storage_slot f (previous_ram prev)).
Proof.
 destruct f;move=> E.
 - exact (MemoryDataQueueEdge.MemoryDataQueueEdge.from_ram v Eval LoadAddress E).
 - exact (MemoryDataQueueEdge.MemoryDataQueueEdge.from_ram v Eval StoreAddress E).
 change (is_zero (Store.acc 10976%num s)=true) in E.
 rewrite /tap (MemoryDataQueueDataChecker.MemoryDataQueueDataChecker.mux_value
   (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v)) E.
 by rewrite (MemoryDataQueueDataRAM.MemoryDataQueueDataRAM.old_value v Eval).
Qed.
Lemma bypass f:is_zero (Store.acc (empty (direction f)) s)=false ->
 Store.acc (tap f) s=C.fit (Fuint 64) (Store.acc (feed f) s).
Proof.
 have snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 destruct f;move=> E.
 - exact (MemoryDataBypass.MemoryDataBypass.bypass snap _ (linked LoadAddress) E).
 - exact (MemoryDataBypass.MemoryDataBypass.bypass snap _ (linked StoreAddress) E).
 change (is_zero (Store.acc 10976%num s)=false) in E.
 by rewrite /tap (MemoryDataQueueDataChecker.MemoryDataQueueDataChecker.mux_value snap) E.
Qed.
End Edge.
Section Actual.
Variables (choices:F.invalid_choices) (init:C.sample) (start:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start.
Theorem storage f xs final stores q:
 RFObservation.logged choices start xs final stores ->
 forall st,C.state_at [::] final=Some st ->
 Store.acc (queue_full (is_load (lane f))) (C.next_registers st)=[::true] ->
 buffered (direction f) stores=Some q ->
 storage_slot f (C.next_memories st)=source f q.
Proof.
 move=> Log. induction Log as [|p prev past i states root Log IH Eval At]; move=> st Root Full Own.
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
 change (buffered (direction f) (lane_store v::past)=Some q) in Own.
 cbn [buffered] in Own.
 change ((if active (lane_store v) (fire (lane f))
   then response (direction f) (lane_store v) past else buffered (direction f) past)=Some q) in Own.
 rewrite /active Fire in Own. rewrite Update. destruct write.
 - have B:=MemoryPayloadOrigin.value choices init start Init _ _ _ _ _ v _ (direction f) q Log Own.
   change (C.fit (Fuint 64) (Store.acc (feed f) (lane_store v))=source f q).
   by rewrite (extract_bundle f _ _ B) fitted.
 destruct pop;first discriminate.
 change (filled=true) in Live.
 change (storage_slot f (previous_ram prev)=source f q).
 rewrite /previous_ram OldRoot. exact (IH old OldRoot ltac:(by rewrite Saved Live) Own).
Qed.
Theorem selected f xs prev i states (v:edge_view choices (F.Cycle (size xs)) prev i states) past q:
 RFObservation.logged choices start xs prev past ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] prev i false=Some states ->
 owner (direction f) (lane_store v::past)=Some q ->
 Store.acc (tap f) (lane_store v)=source f q.
Proof.
 move=> Log Eval. cbn [owner]. rewrite /active.
 case E:(is_zero (Store.acc (empty (direction f)) (lane_store v)));move=> Own.
 - have Nonempty:=MemoryQueuePayloadObservation.MemoryQueuePayloadObservation.full_when_nonempty v (lane f) E.
   have Trace:=MemoryWidthHistory.execute _ _ _ _ _ Log.
   have [previous [filled [At [Saved _]]]]:=MemoryQueueRunHistory.MemoryQueueRunHistory.history
      choices (is_load (lane f)) init start xs Init prev Trace.
   have Cur:Store.acc (queue_full (is_load (lane f))) (lane_store v)=[::filled]
     by rewrite (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.current_carry v _ previous At) Saved.
   have Full:filled=true by destruct filled;[reflexivity|exact (False_rect _ (Nonempty Cur))].
   rewrite Full in Saved.
   have Contents:=storage f _ _ _ q Log previous At Saved Own.
   by rewrite (old v Eval f E) /previous_ram At Contents fitted.
 have B:=MemoryPayloadOrigin.value choices init start Init _ _ _ _ _ v _ (direction f) q Log Own.
 by rewrite (bypass v f E) (extract_bundle f _ _ B) fitted.
Qed.
End Actual.
Print Assumptions selected.
End MemoryPayloadQueue.
