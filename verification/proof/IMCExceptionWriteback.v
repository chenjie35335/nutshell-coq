From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require EffectiveWriteIntent EffectiveWriteIntentBindings
 LSURawWriteIntentBindings DUTAddWenFlow
 WBUControlFields WBUValidCycle GeneralCommitObservation.

Module IMCExceptionWriteback.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ValueFlowCertificates.ValueFlowCertificates ValueFlowTypedTargets.ValueFlowTypedTargets.
Import EffectiveWriteIntent.EffectiveWriteIntent.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids
 LoCircuit.LoCircuit.type_env TE.vtyp.

(* On a live EX edge, 7967 selects either the LSU (1) or CSR (3).
   The two masks are different. The raw intent may be either bit. *)
Definition frontier (csr raw m1 m2 fixup pf : bool) := [::
 (7951%num,(Fuint 1,[::false])); (7963%num,(Fuint 1,[::raw]));
 (7967%num,(Fuint 3,from_nat 3 (if csr then 3 else 1)));
 (8009%num,(Fuint 1,[::true])); (41523%num,(Fuint 1,[::m1]));
 (41526%num,(Fuint 1,[::m2])); (41787%num,(Fuint 1,[::fixup]));
 (41798%num,(Fuint 1,[::pf]))].

Definition enabled (csr raw m1 m2 fixup pf : bool) :=
 raw && ~~ (if csr then fixup else m1 || m2 || pf).

Lemma mask_check csr raw m1 m2 fixup pf :
 check_typed_value_target 41698%num (Fuint 1) [::enabled csr raw m1 m2 fixup pf]
 (run_value_flow (frontier csr raw m1 m2 fixup pf) DUTAddWenFlow.dut_add_wen_nodes) = true.
Proof. destruct csr,raw,m1,m2,fixup,pf; vm_compute; reflexivity. Qed.

Ltac source := apply LSURawWriteIntentBindings.LSURawWriteIntentBindings.control_equation_pending;
 cbn [LSURawWriteIntentBindings.LSURawWriteIntentBindings.control_equation_statements List.In]; tauto.
Ltac equation := apply EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_pending;
 cbn [EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_statements List.In]; tauto.
Ltac wire_type := apply EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.field_type;
 cbn [EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.fields List.In]; tauto.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Lemma equations :
 List.Forall (actual_node_equation choices phase [::] (view_types view) (lane_store view))
   DUTAddWenFlow.dut_add_wen_nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Tag := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _
   EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.node_tags Member.
 have Pending : List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { cbn [DUTAddWenFlow.dut_add_wen_nodes List.In] in Member. equation. }
 destruct st; try discriminate Tag. exact (view_nodes view _ _ Pending).
Qed.

Theorem live_mask (csr:bool) :
 Store.acc 8009%num (lane_store view) = [::true] ->
 Store.acc 7951%num (lane_store view) = [::false] ->
 Store.acc 7967%num (lane_store view) = from_nat 3 (if csr then 3 else 1) ->
 exists raw m1 m2 fixup pf,
 Store.acc 7963%num (lane_store view) = [::raw] /\
 Store.acc 41523%num (lane_store view) = [::m1] /\
 Store.acc 41526%num (lane_store view) = [::m2] /\
 Store.acc 41787%num (lane_store view) = [::fixup] /\
 Store.acc 41798%num (lane_store view) = [::pf] /\
 Store.acc 41698%num (lane_store view) = [::enabled csr raw m1 m2 fixup pf].
Proof.
 move=> Live Flush FU.
 have [raw Raw] := connection_bit view 7963%num 7588%num ltac:(equation) ltac:(wire_type).
 have [m1 M1] := connection_bit view 41523%num 44971%num ltac:(source) ltac:(wire_type).
 have [m2 M2] := connection_bit view 41526%num 44972%num ltac:(source) ltac:(wire_type).
 have [fixup Fixup] := connection_bit view 41787%num 42038%num ltac:(source) ltac:(wire_type).
 have [pf PF] := connection_bit view 41798%num 44973%num ltac:(source) ltac:(wire_type).
 have Inputs : frontier_facts (view_types view) (lane_store view) (frontier csr raw m1 m2 fixup pf).
 { unfold frontier_facts, frontier. repeat constructor; first [assumption|wire_type]. }
 have [_ Result] := checked_typed_value_target_sound _ _ _ _ _ choices phase [::] _ _
   Inputs equations (mask_check csr raw m1 m2 fixup pf).
 exists raw,m1,m2,fixup,pf. by repeat split.
Qed.
End Actual.

(* These cases describe the faulting owner at EX, without any restriction
   on canceled instructions, younger instructions or the upper halfword. *)
Definition fault_owner (s:Store.t) :=
 (Store.acc 7967%num s = from_nat 3 1 /\
   (Store.acc 44971%num s = [::true] \/ Store.acc 44972%num s = [::true])) \/
 (Store.acc 7967%num s = from_nat 3 3 /\ Store.acc 42038%num s = [::true]).

Theorem fault_disables_write {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) :
 Store.acc 8009%num (lane_store view) = [::true] ->
 Store.acc 7951%num (lane_store view) = [::false] ->
 fault_owner (lane_store view) ->

 Store.acc 41698%num (lane_store view) = [::false].
Proof.
 move=> Live Flush [[FU Fault]|[FU Fault]].
 - have [raw [m1 [m2 [fixup [pf [_ [M1 [M2 [_ [_ Result]]]]]]]]]] :=
     live_mask view false Live Flush FU.
   rewrite Result. unfold enabled.
   destruct Fault as [First|Second].
   + have Link := lane_reference_connection view 41523%num 44971%num 1 ltac:(source) ltac:(wire_type).
     rewrite M1 First in Link. change ([::m1] = [::true]) in Link.
     injection Link as Same. rewrite Same. by destruct raw.
   + have Link := lane_reference_connection view 41526%num 44972%num 1 ltac:(source) ltac:(wire_type).
     rewrite M2 Second in Link. change ([::m2] = [::true]) in Link.
     injection Link as Same. rewrite Same. by destruct raw,m1.
 - have [raw [m1 [m2 [fixup [pf [_ [_ [_ [Fixup [_ Result]]]]]]]]]] :=
     live_mask view true Live Flush FU.
   have Link := lane_reference_connection view 41787%num 42038%num 1 ltac:(source) ltac:(wire_type).
   rewrite Fixup Fault in Link. change ([::fixup] = [::true]) in Link.
   rewrite Result. unfold enabled. injection Link as Same. rewrite Same. by destruct raw.
Qed.

Theorem fault_writeback_commit {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices p0 older i0 s0)
 (wb:edge_view choices p1 s0 i1 s1)
 (obs:edge_view choices p2 s1 i2 s2) :
 Store.acc 8009%num (lane_store ex) = [::true] ->
 Store.acc 7951%num (lane_store ex) = [::false] ->
 fault_owner (lane_store ex) ->
 is_zero (Store.acc 8256%num (lane_store ex)) = false ->
 is_zero (Store.acc 1297%num (lane_store ex)) = true ->
 is_zero (Store.acc 8320%num (lane_store ex)) = true ->
 is_zero (Store.acc 7922%num (lane_store wb)) = true ->

 Store.acc 41698%num (lane_store ex) = [::false] /\
 Store.acc 7875%num (lane_store wb) = [::false] /\
 Store.acc 7921%num (lane_store wb) = [::true] /\
 Store.acc 8029%num (lane_store wb) = [::false] /\
 Store.acc 9772%num (lane_store obs) = [::true].
Proof.
 move=> Live Flush Fault Capture Running Kept WBRunning.
 have Disabled := fault_disables_write ex Live Flush Fault.
 have [_ [_ Payload]] := WBUControlFields.WBUControlFields.control_fields_two_views
   choices p0 p1 older i0 s0 i1 s1 ex wb Capture.
 have Valid := WBUValidCycle.WBUValidCycle.valid_two_views
   choices p0 p1 older i0 s0 i1 s1 ex wb Capture Running Kept.
 have Masked : Store.acc 7875%num (lane_store wb) = [::false] by rewrite Payload Disabled.
 have NoWrite : Store.acc 8029%num (lane_store wb) = [::false] by rewrite (wb_qualified_write wb) Masked.
 have [_ Commit] := GeneralCommitObservation.valid_commit_observation_general
   choices p1 p2 s0 i1 s1 i2 s2 wb obs WBRunning Valid.
 by repeat split.
Qed.
Print Assumptions live_mask.
Print Assumptions fault_disables_write.
Print Assumptions fault_writeback_commit.
End IMCExceptionWriteback.
