From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalResetProtocol.
From NutProof Require Import LoEvalInputs LoRootInstances.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution TLBStartup ResetExecution.
Module ActualResetEdge.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module P := LoFormalResetProtocol.LoFormalResetProtocol.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem normal choices inputs result k previous states
 (view:edge_view choices (F.Cycle k) previous (P.cycle_sample inputs k) states) :
 generated_lo_run choices inputs = Some result -> k < R.input_count inputs -> 0 < k ->
 R.eval_module choices (F.Cycle k) 1 [::lo_module_0] 0%num [::] previous
 (P.cycle_sample inputs k) false = Some states ->
 is_zero (Store.acc 2%num (lane_store view)) = true.
Proof.
 move=> Run Bound Positive Eval.
 have Lookup := ResetExecution.ResetExecution.actual_reset_samples choices inputs result Run k Bound.
 have Valid := successful_eval_valid_sample choices (F.Cycle k) 1 [::lo_module_0] 0%num [::]
 previous (P.cycle_sample inputs k) false states lo_module_0_ports lo_module_0_stmts nutcore_top_lookup Eval.
 unfold C.valid_sample in Valid. move/andP:Valid=>[/andP[Unique _] _].
 have Top := ActualResetInputWidth.actual_input view 2%num (or_introl (erefl _)).
 rewrite (ActualResetInputWidth.input_store_lookup _ Unique 2%num [::k == 0] Lookup) in Top.
 rewrite Top. destruct k; first discriminate Positive. reflexivity.
Qed.
Print Assumptions normal.
End ActualResetEdge.
