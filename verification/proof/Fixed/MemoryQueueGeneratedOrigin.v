From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic ResetExecution TLBExecution
 MemoryQueueOccupancyCone MemoryQueueRunHistory.
Module MemoryQueueGeneratedOrigin.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module P := LoRunPrefixSamples.LoRunPrefixSamples.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem from_generated choices inputs result read state :
 generated_lo_run choices inputs = Some result ->
 C.state_at [::] (C.final_state result) = Some state ->
 Store.acc (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.full read) (C.current_values state) <> [::false] ->
 exists initial,
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::]
 (head (C.zero_sample lo_module_0_ports) (P.samples inputs)) true = Some initial /\
 MemoryQueueRunHistory.MemoryQueueRunHistory.pushed choices read initial (P.samples inputs).
Proof.
 move=> Run Root Nonempty.
 have Raw := ResetExecution.ResetExecution.generated_run_original choices inputs result Run.
 have [initial [Init Execute]] := P.successful_run_exact_samples choices 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts inputs result nutcore_top_lookup Raw.
 exists initial. split; first exact Init.
 have Generic : forall xs,
 MemoryQueueRunHistory.MemoryQueueRunHistory.execute choices initial xs = Some (C.final_state result) -> MemoryQueueRunHistory.MemoryQueueRunHistory.pushed choices read initial xs.
 { elim/last_ind => [|xs x IH] Trace.
   - change (Some initial = Some (C.final_state result)) in Trace.
     have Same := Some_inj Trace.
     have [st [At [Zero _]]] := MemoryQueueRunHistory.MemoryQueueRunHistory.initialized read choices _ _ Init.
     rewrite Same Root in At. have Equal := Some_inj At. subst st.
     exact (False_rect _ (Nonempty Zero)).
   - unfold MemoryQueueRunHistory.MemoryQueueRunHistory.execute in Trace. rewrite -cats1 R.execute_samples_append add0n in Trace.
     case Pre:(R.execute_samples choices 0 [::lo_module_0] 0%num xs initial) => [before|] in Trace; last discriminate.
     cbn [R.execute_samples] in Trace.
     case Ev:(R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] before x false) => [after|] in Trace; last discriminate.
     change (Some after = Some (C.final_state result)) in Trace.
     have Same := Some_inj Trace. subst after.
     have [v _] := successful_edge_view _ _ _ _ _ Ev.
     have At := view_root v. rewrite Root in At. have Equal := Some_inj At.
     have Active : Store.acc (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.full read) (lane_store v) <> [::false].
     { unfold lane_store. rewrite -Equal. exact Nonempty. }
     apply MemoryQueueRunHistory.MemoryQueueRunHistory.extend. exact (MemoryQueueRunHistory.MemoryQueueRunHistory.origin choices read _ initial xs Init _ _ _ _ v Pre Active). }
 exact (Generic _ Execute).
Qed.
Print Assumptions from_generated.
End MemoryQueueGeneratedOrigin.
