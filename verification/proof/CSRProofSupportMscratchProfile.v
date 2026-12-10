From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require MscratchJointEffectHistory CSRProofSupportMscratchSimulation CSRProofSupportMscratchPureReadSimulation CSRRegisterSourceKindDecode CSRReadOnlyReferenceDecodeMath ReferenceMscratchBranches.
Module CSRProofSupportMscratchProfile.
(* These clauses classify effects, sources and read semantics.  They never
   assume the cross-side old-state relation or any original predicate. *)
Definition hold_event (dut reference:Store.t) : Prop :=
 is_zero(Store.acc 43834%num dut)=true /\
 ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice reference = 14660%num.
Definition normal_event (dut reference:Store.t) : Prop :=
 exists op, CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.normal_write_support op dut reference.
Definition pure_read_event (dut reference:Store.t) : Prop :=
 exists op,
 List.In op CSRProofSupportMscratchPureReadSimulation.CSRProofSupportMscratchPureReadSimulation.operations /\
 Store.acc 41539%num dut=from_nat 7 op /\
 CSRProofSupportMscratchPureReadSimulation.CSRProofSupportMscratchPureReadSimulation.zero_operand op dut /\
 Store.acc 21679%num reference=zeros 5 /\
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op (Store.acc 14936%num reference).
Definition paired_event dut reference := hold_event dut reference \/ normal_event dut reference \/ pure_read_event dut reference.
Definition three_step_support (dut middle reference:Store.t) : Prop :=
 is_zero(Store.acc 8902%num dut)=true ->
 is_zero(Store.acc 8902%num middle)=true ->
 is_zero(Store.acc 8902%num reference)=true -> paired_event dut reference.
(* A strengthening of the original H.  Its origin/effect updates are exactly
   the original constructors; cached stores come only from those actual views. *)
Inductive profiled_history (choices:LoFormalExpr.LoFormalExpr.invalid_choices) :
 nat -> LoCircuit.LoCircuit.circuit_state -> EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens ->
 (nat -> bits) -> seq MscratchPendingEffect.MscratchPendingEffect.effect -> option Store.t -> Store.t -> Prop :=
| profile_first : forall initial_inputs initial k inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0] 0%num [::] [::] initial_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle k) 1 [::NutCoreModel.lo_module_0] 0%num [::] initial inputs false=Some states ->
 profiled_history choices k states EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens (fun _=>[::]) [::] None (ActualRegisterLane.ActualRegisterLane.lane_store view)
| profile_advance : forall k older i0 s0 i1 s1 tokens origin events previous_store
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k.+1) s0 i1 s1),
 profiled_history choices k s0 tokens origin events previous_store (ActualRegisterLane.ActualRegisterLane.lane_store v0) ->
 (match previous_store with None=>True | Some dut=>three_step_support dut (ActualRegisterLane.ActualRegisterLane.lane_store v0) (ActualRegisterLane.ActualRegisterLane.lane_store v1) end) ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle k.+1) 1 [::NutCoreModel.lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 profiled_history choices k.+1 s1
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k (ActualRegisterLane.ActualRegisterLane.lane_store v0) tokens)
 (EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.record_issue k (ActualRegisterLane.ActualRegisterLane.lane_store v0) origin)
 (MscratchPendingEffect.MscratchPendingEffect.actual_effect v0 k (EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens) (EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens) (EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens)::events)
 (Some(ActualRegisterLane.ActualRegisterLane.lane_store v0)) (ActualRegisterLane.ActualRegisterLane.lane_store v1).
Theorem projects choices k states tokens origin events previous_store current_store :
 profiled_history choices k states tokens origin events previous_store current_store ->
 MscratchJointEffectHistory.MscratchJointEffectHistory.history choices k states tokens origin events.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens origin events previous_store v0 v1 History IH Support Evaluate].
 - exact (MscratchJointEffectHistory.MscratchJointEffectHistory.first choices initial_inputs initial k inputs states view Initialize Evaluate).
 - exact (MscratchJointEffectHistory.MscratchJointEffectHistory.advance choices k older i0 s0 i1 s1 tokens origin events v0 v1 IH Evaluate).
Qed.
Definition all_pairs choices cycle states tokens origin events :=
 exists previous_store current_store, profiled_history choices cycle states tokens origin events previous_store current_store.
Print Assumptions projects.
End CSRProofSupportMscratchProfile.
