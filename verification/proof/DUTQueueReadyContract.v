From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ActualFlatEdgeView DUTQueueReadyFlow DUTQueueReadyView DUTQueueReadyWire.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module W:=DUTQueueReadyWire.QueueReadyWire.
Theorem queue_equal_pointer_ready choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) p0 p1 valid0 valid1 :
 (forall identifier typ word, List.In (identifier,(typ,word)) (queue_ready_equal_frontier p0 p1 valid0 valid1) ->
 Store.acc identifier (V.C.current_values(V.view_state view))=word) ->
 Store.acc (1332%num) (V.C.current_values(V.view_state view))=[::true] /\
 Store.acc (1330%num) (V.C.current_values(V.view_state view))=[::true].
Proof.
 move=> Values.
 have Nodes:=queue_ready_equal_in_view choices phase previous inputs states view p0 p1 valid0 valid1 Values.
 split.
 - apply (W.ready_1332_from_node view).
   exact (proj2 (Nodes (1331%num) (Fuint 1) [::true] (ltac:(cbn[queue_ready_targets List.In];tauto)))).
 - apply (W.ready_1330_from_node view).
   exact (proj2 (Nodes (1329%num) (Fuint 1) [::true] (ltac:(cbn[queue_ready_targets List.In];tauto)))).
Qed.
Print Assumptions queue_equal_pointer_ready.
