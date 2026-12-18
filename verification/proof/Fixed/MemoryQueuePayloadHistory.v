From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution
 MemoryDataBypass MemoryDataQueueMemory MemoryDataQueuePorts MemoryDataQueueEdge
 MemoryQueueOccupancyCone MemoryQueueOccupancyStep MemoryQueueControlBits
 MemoryQueueActualTransition MemoryQueueOrigin MemoryQueueRunHistory.
Module MemoryQueuePayloadHistory.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module H := MemoryQueueOrigin.MemoryQueueOrigin.
Import ActualFlatEdgeView ActualRegisterLane.
Local Notation execute := (MemoryQueueRunHistory.MemoryQueueRunHistory.execute).
Local Notation is_load := (MemoryDataQueuePorts.MemoryDataQueuePorts.is_load).
Local Notation fire := (MemoryDataQueuePorts.MemoryDataQueuePorts.fire).
Local Notation cell := (MemoryDataQueuePorts.MemoryDataQueuePorts.cell).
Local Notation previous_ram := (MemoryDataQueuePorts.MemoryDataQueuePorts.previous_ram).
Local Notation link := (MemoryDataQueueMemory.MemoryDataQueueMemory.link).
Local Notation report := (MemoryDataBypass.MemoryDataBypass.report).
Local Notation size_of := (MemoryDataBypass.MemoryDataBypass.size_of).
Local Notation queue_full := (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.full).
Local Notation queue_event := (MemoryQueueActualTransition.MemoryQueueActualTransition.event).
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Definition packet_value f packet :=
 C.fit (Fuint (size_of (link f))) (Store.acc (report (link f)) packet).
Definition pushed choices f start xs packet :=
 exists prefix sample suffix before after
 (v:edge_view choices (F.Cycle (size prefix)) before sample after),
 xs = prefix ++ sample :: suffix /\ execute choices start prefix = Some before /\
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::]
 before sample false = Some after /\
 H.reset (queue_event v (is_load f)) = false /\
 Store.acc (fire f) (lane_store v) = [::true] /\ packet = lane_store v.
Lemma extend choices f start xs packet sample :
 pushed choices f start xs packet -> pushed choices f start (rcons xs sample) packet.
Proof.
 move=> [prefix [input [suffix [before [after [v [Eq Rest]]]]]]].
 exists prefix,input,(rcons suffix sample),before,after,v.
 split; last exact Rest. by rewrite Eq rcons_cat.
Qed.
Lemma actual_fire {choices phase previous inputs states}
 (v:edge_view choices phase previous inputs states) f b :
 H.push (queue_event v (is_load f)) = b -> Store.acc (fire f) (lane_store v) = [::b].
Proof.
 move=> Push.
 have [bit Word] := MemoryQueueControlBits.MemoryQueueControlBits.bit v (is_load f) true.
 change (Store.acc (fire f) (lane_store v) = [::bit]) in Word.
 change (negb (is_zero (Store.acc (fire f) (lane_store v))) = b) in Push.
 rewrite Word in Push.
 destruct bit,b; cbn in Push; try discriminate; exact Word.
Qed.
Local Opaque MemoryQueueActualTransition.MemoryQueueActualTransition.event.
Theorem history_general choices f
 (memory_value : LoFirrtl.mapmem -> bits) (capture_value : Store.t -> bits)
 (Update : forall phase previous sample states
 (view:edge_view choices phase previous sample states),
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample false = Some states ->
 forall bit, Store.acc (fire f) (lane_store view) = [::bit] ->
 memory_value (C.next_memories (view_state view)) =
 if bit then capture_value (lane_store view) else memory_value (previous_ram previous))
 init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall final state, execute choices start xs = Some final ->
 C.state_at [::] final = Some state ->
 Store.acc (queue_full (is_load f)) (C.next_registers state) = [::true] ->
 exists packet, pushed choices f start xs packet /\
 memory_value (C.next_memories state) = capture_value packet.
Proof.
 move=> Init. elim/last_ind: xs => [|xs sample IH] final state Trace Root Full.
 - have [old [At [_ Zero]]] := MemoryQueueRunHistory.MemoryQueueRunHistory.initialized (is_load f) choices _ _ Init.
   change (Some start = Some final) in Trace. have Same := Some_inj Trace. subst final.
   rewrite Root in At. have Same := Some_inj At. subst old.
   rewrite Zero in Full. discriminate.
 - unfold MemoryQueueRunHistory.MemoryQueueRunHistory.execute in Trace. rewrite -cats1 R.execute_samples_append add0n in Trace.
   case Pre:(R.execute_samples choices 0 [::lo_module_0] 0%num xs start) => [before|] in Trace; last discriminate.
   cbn [R.execute_samples] in Trace.
   case Ev:(R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] before sample false) => [after|] in Trace; last discriminate.
   change (Some after = Some final) in Trace. have Same := Some_inj Trace. subst final.
   have [old [filled [OldRoot [Saved _]]]] :=
    MemoryQueueRunHistory.MemoryQueueRunHistory.history choices (is_load f) init start xs Init before Pre.
   have [v _] := successful_edge_view _ _ _ _ _ Ev.
   have At := view_root v. rewrite Root in At. have Same := Some_inj At. subst state.
   have Current : Store.acc (queue_full (is_load f)) (lane_store v) = [::filled]
    by rewrite (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.current_carry v (is_load f) old OldRoot) Saved.
   have Next := MemoryQueueActualTransition.MemoryQueueActualTransition.next_exact v (is_load f) filled Current.
   rewrite Next in Full.
   have Live : H.next filled (queue_event v (is_load f)) = true := congr1 (head false) Full.
   case E:(queue_event v (is_load f))=>[reset push pop] in Live.
   cbn [H.next] in Live. destruct reset; first discriminate.
   destruct push.
   + have Fire := actual_fire v f true (f_equal H.push E).
     exists (lane_store v). split.
     * exists xs,sample,[::],before,after,v. split; first by rewrite cats1.
       split; first exact Pre. split; first exact Ev.
       split; first exact (f_equal H.reset E).
       exact (conj Fire Logic.eq_refl).
     * exact (Update _ _ _ _ v Ev true Fire).
   + destruct pop; first discriminate.
     change (filled = true) in Live.
     have OldFull : Store.acc (queue_full (is_load f)) (C.next_registers old) = [::true]
      by rewrite Saved Live.
     have [packet [Found Contents]] := IH before old Pre OldRoot OldFull.
     exists packet. split; first exact (extend _ _ _ _ _ _ Found).
     have Fire := actual_fire v f false (f_equal H.push E).
     rewrite (Update _ _ _ _ v Ev false Fire) /MemoryDataQueuePorts.MemoryDataQueuePorts.previous_ram OldRoot.
     exact Contents.
Qed.
Theorem history choices f init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall final state, execute choices start xs = Some final ->
 C.state_at [::] final = Some state ->
 Store.acc (queue_full (is_load f)) (C.next_registers state) = [::true] ->
 exists packet, pushed choices f start xs packet /\
 cell f (C.next_memories state) = packet_value f packet.
Proof.
 refine (history_general choices f (cell f) (packet_value f) _ init start xs).
 move=> phase previous sample states view Eval bit Fire.
 exact (MemoryDataQueueEdge.MemoryDataQueueEdge.update view Eval f bit Fire).
Qed.
Print Assumptions actual_fire.
Print Assumptions history_general.
Print Assumptions history.
End MemoryQueuePayloadHistory.
