From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoRunObservation.
From NutFixed Require Import FixedNutCoreModel ResetExecution TLBExecution CheckerRows
 EdgeSnapshot RFPortForwardOperands.

Module ForwardEdge.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFForwardOperands.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base.
Definition reads s := forall right,
 Store.acc (source_kind right) s = [::false] ->
 Store.acc (operand right) s = forwarded right s.

Theorem edge {choices phase previous inputs states}
 (v:edge_view choices phase previous inputs states) : reads (lane_store v).
Proof. exact (actual (EdgeSnapshot.snapshot v)). Qed.

(* This includes the initial observation of a trace with no samples. *)
Theorem generated choices inputs result :
 generated_lo_run choices inputs = Some result ->
 exists state, C.state_at [::] (C.final_state result) = Some state /\ reads (C.current_values state).
Proof.
 move=> Run.
 eapply (successful_run_observation choices (N.of_nat 0) [::lo_module_0] inputs result
  (fun _ states => exists state, C.state_at [::] states = Some state /\ reads (C.current_values state)));
  last exact (ResetExecution.generated_run_original choices inputs result Run).
 move=> phase previous sample resetting states Eval.
 have [state [te Snap]]:=S.evaluated _ _ _ _ _ _ Eval.
 exists state. exact (conj (S.root Snap) (actual Snap)).
Qed.
Print Assumptions edge.
Print Assumptions generated.
End ForwardEdge.
