From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ActualFlatEdgeView DUTQueueTailTypes DUTQueueTailHoldView DUTQueueTailStallFlow.
Module QSV:=ActualFlatEdgeView.ActualFlatEdgeView.
Theorem queue_tail_stall_in_view choices phase previous inputs states
 (view:QSV.edge_view choices phase previous inputs states) p0 p1 ready0 ready1 valid0 valid1 f0 f2 f3 :
 (valid0 && ready0)=false -> (valid1 && ready1)=false ->
 (forall identifier typ word, List.In (identifier,(typ,word)) (queue_tail_stall_frontier p0 p1 ready0 ready1 valid0 valid1 f0 f2 f3) ->
 Store.acc identifier (QSV.C.current_values(QSV.view_state view))=word) ->
 TE.vtyp (311%num) (QSV.view_types view)=Fuint 2 /\
 Store.acc (311%num) (QSV.C.current_values(QSV.view_state view))=[::p0;p1].
Proof.
 move=> No0 No1 Values.
 apply (queue_tail_stall_from_frontiers choices phase [::] (QSV.view_types view)
 (QSV.C.current_values(QSV.view_state view)) p0 p1 ready0 ready1 valid0 valid1 f0 f2 f3 No0 No1).
 - apply List.Forall_forall. move=> [identifier [typ word]] Member. split.
   + have Types:=queue_tail_types_in_view choices phase previous inputs states view.
     apply (proj1(List.Forall_forall _ _) Types (identifier,typ)).
     cbn[queue_tail_stall_frontier List.In] in Member.
     repeat destruct Member as [Equal|Member]; try contradiction; inversion Equal; subst;
       cbn[queue_tail_type_frontier List.In]; tauto.
   + exact (Values _ _ _ Member).
 - exact (queue_tail_nodes_in_view choices phase previous inputs states view).
Qed.
Print Assumptions queue_tail_stall_in_view.
