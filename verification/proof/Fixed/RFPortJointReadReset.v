From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 CheckerWiring PCPortRegisters RFPortJointBusyOrigin TLBStartup ResetExecution.
From NutProof Require Import LoRunPrefixSamples.
From NutProof Require Import LoEvalInputs LoRootInstances.
Module RFJointReadReset.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples.
Lemma p1297:chain S.table S.base regs 1 1297%num 2%num [::102334].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env R.eval_module.
Lemma sample_bit choices inputs result xs i rest :
 generated_lo_run choices inputs=Some result ->
 samples inputs=xs++i::rest ->
 C.lookup 2%num i=Some [::size xs==0].
Proof.
 move=> Run Split.
 have Count:R.input_count inputs = size xs + size (i::rest).
 { transitivity (size (samples inputs)); first by rewrite /samples size_map size_iota.
   rewrite Split. exact (mathcomp.ssreflect.seq.size_cat _ _). }
 have Bound:size xs < R.input_count inputs.
 { rewrite Count. change (size xs < size xs + (size rest).+1). by rewrite addnS ltnS leq_addr. }
 have Eq:=f_equal (fun ys=>nth i ys (size xs)) Split.
 change (nth i (samples inputs) (size xs) = nth i (cat xs (i::rest)) (size xs)) in Eq.
 rewrite mathcomp.ssreflect.seq.nth_cat ltnn subnn /samples (nth_map 0) in Eq; last by rewrite size_iota.
 rewrite nth_iota in Eq;last exact Bound. rewrite add0n in Eq.
 have At:i=sample_at inputs (size xs):=Logic.eq_sym Eq. rewrite At. exact (ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run _ Bound).
Qed.
Theorem normal choices inputs result start xs rest previous sample states
 (view:edge_view choices (F.Cycle (size xs)) previous sample states) :
 generated_lo_run choices inputs=Some result -> ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++sample::rest -> ProtocolRun.execute choices start xs previous ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] previous sample false=Some states ->
 RFJointBusyOrigin.pending (C.next_registers (view_state view)) ->
 is_zero (Store.acc 2%num (lane_store view))=true.
Proof.
 move=> Run Init Split Exec Eval Next.
 have [Low _]:=RFJointBusyOrigin.origin choices _ start xs _ _ _ _ view Init Exec Next.
 have Lookup:=sample_bit _ _ _ _ _ _ Run Split.
 have Valid := successful_eval_valid_sample choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::]
   previous sample false states lo_module_0_ports lo_module_0_stmts nutcore_top_lookup Eval.
 unfold C.valid_sample in Valid. move/andP:Valid=>[/andP[Unique _] _].
 have Top := ActualResetInputWidth.actual_input view 2%num (or_introl (erefl _)).
 rewrite (ActualResetInputWidth.input_store_lookup sample Unique 2%num [::size xs==0] Lookup) in Top.
 unfold lane_store in Top,Low |- *.
 rewrite (path_value (PCPortRegisters.PCPortRegisters.snap view) _ _ _ _ p1297) Top in Low.
 rewrite Top. by case: (size xs==0) in Low |- *.
Qed.
Print Assumptions normal.
End RFJointReadReset.
