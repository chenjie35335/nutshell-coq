From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require PipelineResetCoherence.
From NutProof Require DUTRFSharedTransitionView.

Module IMCExceptionWritebackRetire.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import DUTRFSharedMetadata.DUTRFSharedMetadata.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids
 LoCircuit.LoCircuit.type_env TE.vtyp.

Definition held (wb obs:Store.t) := forall p, List.In p lanes ->
 Store.acc (rf_register p) obs = Store.acc (rf_register p) wb.

Section Retire.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices p0 older i0 s0)
 (wb:edge_view choices p1 s0 i1 s1)
 (obs:edge_view choices p2 s1 i2 s2).

Lemma physical_hold :
 is_zero (Store.acc 1297%num (lane_store wb)) = true ->
 Store.acc 8029%num (lane_store wb) = [::false] ->
 held (lane_store wb) (lane_store obs).
Proof.
 move=> Running Disabled p Member.
 have [Reset _] := PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal
   choices p1 s0 i1 s1 wb.
 have IDs : rf_reset p = 8144%num /\ rf_write_enable p = 8029%num.
 { unfold lanes in Member. apply List.in_map_iff in Member as [iw [Equal _]].
   subst p. split; reflexivity. }
 have [R W] := IDs.
 rewrite (DUTRFSharedTransitionView.DUTRFSharedTransitionView.lane_transition_three_views
   p choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 ex wb obs Member).
 unfold DUTRFSharedTransitionView.DUTRFSharedTransitionView.transition_value.
 by rewrite R W Reset Running Disabled.
Qed.

End Retire.
Print Assumptions physical_hold.
End IMCExceptionWritebackRetire.
