From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 DUTIssueCaptureProgress DUTALUForwardValue DUTLSUForwardValue DUTLSUCommitBinding
 WBUFiveLaneBindings WBUFiveLaneCapture WBUFiveLaneContract.
Module DUTLSUForwardWriteback.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module C := LoCircuit.LoCircuit.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma lsu_commit_value_in_view {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 Store.acc (8259%num) (L.lane_store view) =
 C.fit (Fuint 64) (Store.acc (41694%num) (L.lane_store view)).
Proof.
 have Typ : TE.vtyp (8259%num) (V.view_types view)=Fuint 64.
 { apply WBUFiveLaneCapture.WBUFiveLaneCapture.field_type.
   exact (WBUFiveLaneBindings.WBUFiveLaneBindings.commit_field WBUFiveLaneBindings.WBUFiveLaneBindings.LsuLane). }
 have [word [Eval Value]] := V.view_connections view (8259%num)
 (@Eref VarOrder.T (41694%num)) DUTLSUCommitBinding.DUTLSUCommitBinding.commit_pending.
 change (Some (Store.acc (41694%num) (L.lane_store view))=Some word) in Eval.
 have Equal := Some_inj Eval. by rewrite -Equal Typ in Value.
Qed.
(* Captured payload only: no claim about valid WB, memory transactions, or
   LSU ISA effects. No A-extension correctness is asserted. *)
Theorem lsu_forward_to_next_wb_data choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)
 (after:V.edge_view choices p1 s0 i1 s1) :
 is_zero (Store.acc (8256%num) (L.lane_store before))=false ->
 Store.acc (7967%num) (L.lane_store before)=from_nat 3 1 ->
 Store.acc (8025%num) (L.lane_store after)=Store.acc (8017%num) (L.lane_store before).
Proof.
 move=> Capture FU.
 have Data := WBUFiveLaneContract.WBUFiveLaneContract.captured_fu_to_next_wb_data
 choices p0 p1 older i0 s0 i1 s1 before after 1 Logic.eq_refl Capture FU.
 change (Store.acc (8025%num) (L.lane_store after)=
 C.fit (Fuint 64) (Store.acc (8259%num) (L.lane_store before))) in Data.
 have Commit := lsu_commit_value_in_view before.
 have Forward := DUTLSUForwardValue.DUTLSUForwardValue.lsu_forward_value_in_view
 choices p0 older i0 s0 before FU.
 by rewrite Data Commit AFV.fit_idempotent Forward.
Qed.
Theorem lsu_issue_forward_to_next_wb_data choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)
 (after:V.edge_view choices p1 s0 i1 s1) :
 is_zero (Store.acc (8324%num) (L.lane_store before))=false ->
 is_zero (Store.acc (8009%num) (L.lane_store before))=false ->
 Store.acc (7967%num) (L.lane_store before)=from_nat 3 1 ->
 Store.acc (8025%num) (L.lane_store after)=Store.acc (8017%num) (L.lane_store before).
Proof.
 move=> Issue Live FU.
 apply (lsu_forward_to_next_wb_data choices p0 p1 older i0 s0 i1 s1 before after).
 - exact (ICP.issue_capture_with_live_ex_advances_wb choices p0 older i0 s0 before Issue Live).
 - exact FU.
Qed.
Print Assumptions lsu_commit_value_in_view.
Print Assumptions lsu_forward_to_next_wb_data.
Print Assumptions lsu_issue_forward_to_next_wb_data.
End DUTLSUForwardWriteback.
