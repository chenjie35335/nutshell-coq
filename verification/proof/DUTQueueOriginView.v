From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTQueuePacketOriginHistory.
Module DUTQueueOriginView.
Theorem history_view choices k states origins :
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices k states origins ->
 exists previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states), True.
Proof.
 move=> History. destruct History as [initial_inputs initial k inputs states view Initialize Run |
 k older i0 s0 i1 s1 origins v0 v1 History Run].
 - exists initial,inputs,view. exact I.
 - exists s0,i1,v1. exact I.
Qed.
Print Assumptions history_view.
End DUTQueueOriginView.
