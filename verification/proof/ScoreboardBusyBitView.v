From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 ScoreboardBusyBindings ScoreboardBusyTransition ScoreboardBusyBitFacts.
Module ScoreboardBusyBitView.
Import ScoreboardBusyBindings.ScoreboardBusyBindings.





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := cbn [control_equation_statements List.In]; tauto.

Lemma mask_widths {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 size (Store.acc (46032%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = 32 /\
 size (Store.acc (46029%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = 32.
Proof.
 have P1 : List.In lo_module_0_stmt_16475 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply control_equation_pending. member. }
 have P2 : List.In lo_module_0_stmt_16476 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply control_equation_pending. member. }
 have P3 : List.In lo_module_0_stmt_16479 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply control_equation_pending. member. }
 have P4 : List.In lo_module_0_stmt_16480 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply control_equation_pending. member. }
 have [T1 _] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ P1.
 change (TE.vtyp (46041%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32) in T1.
 have [T3 _] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ P3.
 change (TE.vtyp (46038%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32) in T3.
 have [_ [word2 [_ E2]]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ P2.
 cbn [LoFirrtl.type_of_fexpr] in E2. rewrite T1 in E2.
 change (Store.acc (46032%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = firrtl.LoCircuit.LoCircuit.fit (Fuint 32) word2) in E2.
 have [_ [word4 [_ E4]]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ P4.
 cbn [LoFirrtl.type_of_fexpr] in E4. rewrite T3 in E4.
 change (Store.acc (46029%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = firrtl.LoCircuit.LoCircuit.fit (Fuint 32) word4) in E4.
 split; [by rewrite E2 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low | by rewrite E4 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low].
Qed.
Lemma busy_width_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 size (Store.acc (45968%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = 32.
Proof.
 have Carry := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 (45968%num) 32 (8145%num)
 busy_decl_prefix busy_decl_suffix (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)
 busy_decl_split busy_decl_after busy_pending_frame.
 have [word [_ Next]] := NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value v0 (45968%num) 32 (8145%num)
 busy_decl_prefix busy_decl_suffix busy_drive_prefix busy_drive_suffix busy_driver_body
 busy_decl_split busy_drive_split busy_reg_member busy_decl_before busy_decl_after busy_drive_after.
 by rewrite Carry Next NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.

Theorem busy_next_bit choices p0 p1 older i0 s0 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) index :
 is_zero (Store.acc (8144%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = true ->
 is_zero (Store.acc (8013%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = true ->
 0 < index -> index < 32 ->
 nth false (Store.acc (45968%num) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))) index =
 (nth false (Store.acc (45968%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) index &&
   ~~ nth false (Store.acc (46032%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) index) ||
 nth false (Store.acc (46029%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) index.
Proof.
 move=> Reset Flush Positive Bound.
 have BW := busy_width_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1.
 have [CW SW] := mask_widths v1.
 rewrite (ScoreboardBusyTransition.ScoreboardBusyTransition.busy_next_transition v1).
 unfold ScoreboardBusyTransition.ScoreboardBusyTransition.transition_value.
 rewrite Reset Flush.
 exact (NutProof.ScoreboardBusyBitFacts.ScoreboardBusyBitFacts.normal_bit _ _ _ index BW SW CW Positive Bound).
Qed.
Theorem busy_next_zero_bit choices p0 p1 older i0 s0 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 nth false (Store.acc (45968%num) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))) 0 = false.
Proof.
 have BW := busy_width_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1.
 have [CW SW] := mask_widths v1.
 rewrite (ScoreboardBusyTransition.ScoreboardBusyTransition.busy_next_transition v1).
 unfold ScoreboardBusyTransition.ScoreboardBusyTransition.transition_value.
 case: (is_zero (Store.acc (8144%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1))); last reflexivity.
 case: (is_zero (Store.acc (8013%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1))).
 - exact (NutProof.ScoreboardBusyBitFacts.ScoreboardBusyBitFacts.normal_bit_zero _ _ _ BW SW CW).
 - change (nth false (NutProof.ScoreboardBusyBitFacts.ScoreboardBusyBitFacts.flush_update (Store.acc (45968%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1))) 0 = false).
   by rewrite (NutProof.ScoreboardBusyBitFacts.ScoreboardBusyBitFacts.flush_update_zero _ BW).
Qed.
Theorem busy_next_flush_zero choices p0 p1 older i0 s0 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 is_zero (Store.acc (8013%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = false ->
 Store.acc (45968%num) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)) = nseq 32 false.
Proof.
 move=> Flush.
 have BW := busy_width_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1.
 rewrite (ScoreboardBusyTransition.ScoreboardBusyTransition.busy_next_transition v1).
 unfold ScoreboardBusyTransition.ScoreboardBusyTransition.transition_value.
 rewrite Flush. case: (is_zero (Store.acc (8144%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1))); last reflexivity.
 exact (NutProof.ScoreboardBusyBitFacts.ScoreboardBusyBitFacts.flush_update_zero _ BW).
Qed.
Theorem busy_next_set_wins choices p0 p1 older i0 s0 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) index :
 is_zero (Store.acc (8144%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = true ->
 is_zero (Store.acc (8013%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = true ->
 0 < index -> index < 32 ->
 nth false (Store.acc (46029%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) index = true ->
 nth false (Store.acc (45968%num) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))) index = true.
Proof.
 move=> Reset Flush Positive Bound SetBit.
 by rewrite (busy_next_bit choices p0 p1 older i0 s0 i1 s1 v0 v1 index Reset Flush Positive Bound) SetBit orbT.
Qed.
Theorem busy_next_preserves_unmasked choices p0 p1 older i0 s0 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) index :
 is_zero (Store.acc (8144%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = true ->
 is_zero (Store.acc (8013%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = true ->
 0 < index -> index < 32 ->
 nth false (Store.acc (46032%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) index = false ->
 nth false (Store.acc (46029%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) index = false ->
 nth false (Store.acc (45968%num) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))) index =
 nth false (Store.acc (45968%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) index.
Proof.
 move=> Reset Flush Positive Bound ClearBit SetBit.
 by rewrite (busy_next_bit choices p0 p1 older i0 s0 i1 s1 v0 v1 index Reset Flush Positive Bound) ClearBit SetBit /= andbT orbF.
Qed.
Print Assumptions busy_next_bit.
Print Assumptions busy_next_zero_bit.
Print Assumptions busy_next_flush_zero.
Print Assumptions busy_next_set_wins.
Print Assumptions busy_next_preserves_unmasked.
End ScoreboardBusyBitView.
