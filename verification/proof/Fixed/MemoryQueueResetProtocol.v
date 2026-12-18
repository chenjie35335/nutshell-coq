From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import UpdatedStatic TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 ActualEdgeSnapshot ResetExecution MemoryQueueOccupancyStep MemoryQueueOccupancyReset.
Module MemoryQueueResetProtocol.
Import ActualFlatEdgeView ActualRegisterLane ProtocolRun CheckerRows.CheckerRows
.
Lemma route read : chain S.table S.base regs 1 (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.reset read) 2%num
 [::if read then 92354 else 92361;92389;93048;94129;102334].
Proof. destruct read; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env TE.vtyp.
Lemma from_sample {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) read b :
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample false = Some states ->
 C.lookup 2%num sample = Some [::b] -> Store.acc (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.reset read) (lane_store view)=[::b].
Proof.
 move=> Eval Lookup.
 have Valid := successful_eval_valid_sample choices phase 1 [::lo_module_0] 0%num [::]
   previous sample false states lo_module_0_ports lo_module_0_stmts nutcore_top_lookup Eval.
 unfold C.valid_sample in Valid. move/andP:Valid=>[/andP[Unique _] _].
 have Top := ActualResetInputWidth.actual_input view 2%num (or_introl (erefl _)).
 rewrite (ActualResetInputWidth.input_store_lookup sample Unique 2%num [::b] Lookup) in Top.
 unfold lane_store in Top.
 by rewrite /lane_store (path_value (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) _ _ _ _ (route read)) Top; destruct b.
Qed.
Theorem clear_first choices inputs result previous states
 (view:edge_view choices (F.Cycle 0) previous
 (LoFormalResetProtocol.LoFormalResetProtocol.cycle_sample inputs 0) states) read :
 generated_lo_run choices inputs = Some result -> 0 < R.input_count inputs ->
 R.eval_module choices (F.Cycle 0) 1 [::lo_module_0] 0%num [::] previous
 (LoFormalResetProtocol.LoFormalResetProtocol.cycle_sample inputs 0) false = Some states ->
 Store.acc (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.full read) (C.next_registers (view_state view)) = [::false].
Proof.
 move=> Run Bound Eval.
 have Lookup := ResetExecution.ResetExecution.actual_reset_samples choices inputs result Run 0 Bound.
 have Reset := from_sample view read true Eval Lookup.
 apply (MemoryQueueOccupancyReset.MemoryQueueOccupancyReset.clear view read). by rewrite Reset.
Qed.
Print Assumptions clear_first.
End MemoryQueueResetProtocol.
