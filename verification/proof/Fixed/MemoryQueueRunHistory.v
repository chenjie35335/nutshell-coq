From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution
 MemoryQueueOccupancyCone MemoryQueueOccupancyStep MemoryQueueActualTransition MemoryQueueOrigin.
Module MemoryQueueRunHistory.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module H := MemoryQueueOrigin.MemoryQueueOrigin.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module
 MemoryQueueActualTransition.MemoryQueueActualTransition.event.
Lemma initialized read choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.full read) (C.current_values st) = [::false] /\
 Store.acc (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.full read) (C.next_registers st) = [::false].
Proof.
 move=> Init. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.binding read.
 exact (TLBExecution.RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1
 [::lo_module_0] 0%num [::] [::] sample states lo_module_0_ports lo_module_0_stmts
 (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.full read) 1 (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.clock read) (take (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.declaration read) lo_module_0_stmts)
 (drop (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.declaration read).+1 lo_module_0_stmts) nutcore_top_lookup
 (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.declaration_split read) After (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.pending_frame read) Init).
Qed.
Definition execute choices start xs := R.execute_samples choices 0 [::lo_module_0] 0%num xs start.
Definition pushed choices read start xs :=
 exists prefix sample suffix before after
 (v:edge_view choices (F.Cycle (size prefix)) before sample after),
 xs = prefix ++ sample :: suffix /\ execute choices start prefix = Some before /\
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::]
 before sample false = Some after /\
 H.reset (MemoryQueueActualTransition.MemoryQueueActualTransition.event v read) = false /\ H.push (MemoryQueueActualTransition.MemoryQueueActualTransition.event v read) = true.
Lemma extend choices read start xs sample :
 pushed choices read start xs -> pushed choices read start (rcons xs sample).
Proof.
 move=> [prefix [input [suffix [before [after [v [Eq Rest]]]]]]].
 exists prefix,input,(rcons suffix sample),before,after,v.
 split; last exact Rest. by rewrite Eq rcons_cat.
Qed.
Theorem history choices read init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall final, execute choices start xs = Some final ->
 exists state filled, C.state_at [::] final = Some state /\
 Store.acc (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.full read) (C.next_registers state) = [::filled] /\
 (filled = true -> pushed choices read start xs).
Proof.
 move=> Init. elim/last_ind: xs => [|xs sample IH] final Trace.
 - have [state [Root [_ Zero]]] := initialized read _ _ _ Init.
   change (Some start = Some final) in Trace. have Same := Some_inj Trace. subst final.
   exists state,false. repeat split; auto. discriminate.
 - unfold execute in Trace. rewrite -cats1 R.execute_samples_append add0n in Trace.
   case Pre:(R.execute_samples choices 0 [::lo_module_0] 0%num xs start) => [before|] in Trace; last discriminate.
   cbn [R.execute_samples] in Trace.
   case Ev:(R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] before sample false) => [after|] in Trace; last discriminate.
   change (Some after = Some final) in Trace. have Same := Some_inj Trace. subst final.
   have [old [filled [Root [Saved Prior]]]] := IH before Pre.
   have [v _] := successful_edge_view _ _ _ _ _ Ev.
   have Current : Store.acc (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.full read) (lane_store v) = [::filled]
    by rewrite (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.current_carry v read old Root) Saved.
   have Next := MemoryQueueActualTransition.MemoryQueueActualTransition.next_exact v read filled Current.
   exists (view_state v),(H.next filled (MemoryQueueActualTransition.MemoryQueueActualTransition.event v read)).
   split; first exact (view_root v). split; first exact Next.
   case E:(MemoryQueueActualTransition.MemoryQueueActualTransition.event v read)=>[reset push pop].
   unfold H.next; cbn. destruct reset; first discriminate.
   destruct push.
   + move=> _. exists xs,sample,[::],before,after,v.
     split; first by rewrite cats1.
     split; first exact Pre. split; first exact Ev.
     split; [exact (f_equal H.reset E)|exact (f_equal H.push E)].
   + destruct pop; first discriminate.
     move=> Live. apply extend. exact (Prior Live).
Qed.
Theorem origin choices read init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall phase previous sample states (view:edge_view choices phase previous sample states),
 execute choices start xs = Some previous ->
 Store.acc (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.full read) (lane_store view) <> [::false] ->
 pushed choices read start xs.
Proof.
 move=> Init phase previous sample states view Trace Nonempty.
 have [old [filled [Root [Saved Prior]]]] := history choices read init start xs Init previous Trace.
 have Current : Store.acc (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.full read) (lane_store view) = [::filled]
  by rewrite (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.current_carry view read old Root) Saved.
 destruct filled; first exact (Prior Logic.eq_refl).
 exact (False_rect _ (Nonempty Current)).
Qed.
Print Assumptions origin.
Print Assumptions history.
End MemoryQueueRunHistory.
