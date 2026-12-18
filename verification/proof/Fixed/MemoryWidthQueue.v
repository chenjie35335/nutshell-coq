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
 CheckerWiring MemoryWidthHistory MemoryWidthCode MemoryWidthSignal ForwardNodes.
Module MemoryWidthQueue.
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
Definition port (load:bool):=if load then LoadWidth else StoreWidth.
Definition empty load:=MemoryDataBypass.MemoryDataBypass.empty_flag (link (port load)).
Definition driver load:=left_source (MemoryDataBypass.MemoryDataBypass.path (link (port load))).
(* Evaluate the single physical entry before the current sample. An
   overwrite at the current sample therefore cannot change the old read. *)
Fixpoint saved load (stores:seq Store.t) : bits :=
 match stores with
 | [::]=>[::]
 | x::past=>if active x (fire (port load)) then response_size load x past else saved load past
 end.
Definition observed load stores:=
 match stores with
 | [::]=>[::]
 | x::past=>if active x (empty load) then response_size load x past else saved load past
 end.
Lemma exact_width bs:C.fit (Fuint 7) (extract_size bs)=extract_size bs.
Proof.
 case:bs=>[|a [|b [|c [|d z]]]];try reflexivity. all:destruct a,b,c;reflexivity.
Qed.
Section Actual.
Variables (choices:F.invalid_choices) (init:C.sample) (start:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start.
Theorem storage load xs final stores:
 RFObservation.logged choices start xs final stores ->
 forall st,C.state_at [::] final=Some st ->
 Store.acc (queue_full (is_load (port load))) (C.next_registers st)=[::true] ->
 cell (port load) (C.next_memories st)=extract_size (saved load stores).
Proof.
 move=> Log. induction Log as [|p prev past i states root Log IH Eval At]; move=> st Root Full.
 - have [old [Here [_ Zero]]]:=MemoryQueueRunHistory.MemoryQueueRunHistory.initialized (is_load (port load)) _ _ _ Init.
   rewrite Root in Here. have Same:=Some_inj Here. subst old. by rewrite Zero in Full.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root,At. have E:=Some_inj Root. have H:=Some_inj At. subst st root.
 have Trace:=MemoryWidthHistory.execute _ _ _ _ _ Log.
 have [old [filled [OldRoot [Saved _]]]]:=MemoryQueueRunHistory.MemoryQueueRunHistory.history
    choices (is_load (port load)) init start p Init prev Trace.
 have Current:Store.acc (queue_full (is_load (port load))) (lane_store v)=[::filled]
   by rewrite (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.current_carry v _ old OldRoot) Saved.
 rewrite (MemoryQueueActualTransition.MemoryQueueActualTransition.next_exact v _ filled Current) in Full.
 have Live:next filled (queue_event v (is_load (port load)))=true:=congr1 (head false) Full.
 case T:(queue_event v (is_load (port load)))=>[reset write pop] in Live.
 cbn [next] in Live. destruct reset; first discriminate.
 have Fire:=MemoryQueuePayloadHistory.MemoryQueuePayloadHistory.actual_fire v (port load) write (f_equal push T).
 have Update:=MemoryDataQueueEdge.MemoryDataQueueEdge.update v Eval (port load) write Fire.
 change (cell (port load) (C.next_memories (view_state v))=
    extract_size (saved load (lane_store v::past))).
 cbn [saved]. rewrite /active Fire Update. destruct write.
 - have Value:=MemoryWidthHistory.value choices init start Init _ _ _ _ _ v _ load Log.
   destruct load;exact Value.
 destruct pop;first discriminate.
 change (filled=true) in Live.
 rewrite /previous_ram OldRoot. exact (IH old OldRoot ltac:(by rewrite Saved Live)).
Qed.
Theorem selected load xs prev i states (v:edge_view choices (F.Cycle (size xs)) prev i states) past:
 RFObservation.logged choices start xs prev past ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] prev i false=Some states ->
 Store.acc (driver load) (lane_store v)=extract_size (observed load (lane_store v::past)).
Proof.
 move=> Log Eval. cbn [observed]. rewrite /active.
 case E:(is_zero (Store.acc (empty load) (lane_store v))).
 - have Nonempty:=MemoryQueuePayloadObservation.MemoryQueuePayloadObservation.full_when_nonempty v (port load) E.
   have Trace:=MemoryWidthHistory.execute _ _ _ _ _ Log.
   have [old [filled [At [Saved _]]]]:=MemoryQueueRunHistory.MemoryQueueRunHistory.history
      choices (is_load (port load)) init start xs Init prev Trace.
   have Cur:Store.acc (queue_full (is_load (port load))) (lane_store v)=[::filled]
     by rewrite (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.current_carry v _ old At) Saved.
   have Full:filled=true by destruct filled;[reflexivity|exact (False_rect _ (Nonempty Cur))].
   rewrite Full in Saved.
   have Contents:=storage load _ _ _ Log old At Saved.
   have R:=MemoryDataQueueEdge.MemoryDataQueueEdge.from_ram v Eval (port load) E.
   rewrite /previous_ram At Contents in R.
   have Len:MemoryDataBypass.MemoryDataBypass.size_of (link (port load))= 7 by destruct load.
   rewrite Len in R. rewrite /driver R.
   change (C.fit (Fuint 7) (extract_size (saved load past))=extract_size (saved load past)).
   exact (exact_width (saved load past)).
 have B:=MemoryDataBypass.MemoryDataBypass.bypass (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v)
     (link (port load)) (linked _) E.
 have Value:=MemoryWidthHistory.value choices init start Init _ _ _ _ _ v _ load Log.
 rewrite /driver B. destruct load;exact Value.
Qed.
End Actual.
Print Assumptions selected.
End MemoryWidthQueue.
