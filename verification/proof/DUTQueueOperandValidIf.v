From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone DUTQueueOperandNodes DUTQueueOperandView DUTQueueOperandSlot0Types QueueSlot0ValidIf ActualFlatEdgeView.
Module QO := ActualFlatEdgeView.ActualFlatEdgeView.
Module QZ := QueueSlot0ValidIf.QueueSlot0ValidIf.
Lemma queue_operand_frontier_type choices phase previous inputs states (view:QO.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) queue_operand_slot0_type_frontier -> TE.vtyp identifier (QO.view_types view)=typ.
Proof. move=> Member. exact (proj1 (List.Forall_forall _ _) (queue_operand_slot0_types_in_view choices phase previous inputs states view) (identifier,typ) Member). Qed.
Theorem queue_validif_2173_in_view choices phase previous inputs states
 (view:QO.edge_view choices phase previous inputs states) :
 Store.acc (312%num) (QO.C.current_values (QO.view_state view)) = [::false;false] ->
 TE.vtyp (2173%num) (QO.view_types view)=Fuint 1 /\
 Store.acc (2173%num) (QO.C.current_values (QO.view_state view)) = DAC.fit (Fuint 1) (Store.acc (857%num) (QO.C.current_values (QO.view_state view))).
Proof.
 move=> Tail.
 apply (QZ.index_zero_validif_value choices phase [::] (QO.view_types view) (QO.C.current_values (QO.view_state view)) (2173%num) (312%num) (857%num) 1).
 - apply queue_operand_frontier_type. cbn[queue_operand_slot0_type_frontier List.In];tauto.
 - exact Tail.
 - apply queue_operand_frontier_type. cbn[queue_operand_slot0_type_frontier List.In];tauto.
 - apply (proj1 (List.Forall_forall _ _) (queue_operand_view_equations choices phase previous inputs states view)
 (@Snode VarOrder.T (2173%num) (@Evalidif VarOrder.T (QZ.index_zero (312%num)) (@Eref VarOrder.T (857%num))))).
 cbn[queue_operand_statements QZ.index_zero List.In];tauto.
Qed.
Print Assumptions queue_validif_2173_in_view.
Theorem queue_validif_2176_in_view choices phase previous inputs states
 (view:QO.edge_view choices phase previous inputs states) :
 Store.acc (312%num) (QO.C.current_values (QO.view_state view)) = [::false;false] ->
 TE.vtyp (2176%num) (QO.view_types view)=Fuint 1 /\
 Store.acc (2176%num) (QO.C.current_values (QO.view_state view)) = DAC.fit (Fuint 1) (Store.acc (854%num) (QO.C.current_values (QO.view_state view))).
Proof.
 move=> Tail.
 apply (QZ.index_zero_validif_value choices phase [::] (QO.view_types view) (QO.C.current_values (QO.view_state view)) (2176%num) (312%num) (854%num) 1).
 - apply queue_operand_frontier_type. cbn[queue_operand_slot0_type_frontier List.In];tauto.
 - exact Tail.
 - apply queue_operand_frontier_type. cbn[queue_operand_slot0_type_frontier List.In];tauto.
 - apply (proj1 (List.Forall_forall _ _) (queue_operand_view_equations choices phase previous inputs states view)
 (@Snode VarOrder.T (2176%num) (@Evalidif VarOrder.T (QZ.index_zero (312%num)) (@Eref VarOrder.T (854%num))))).
 cbn[queue_operand_statements QZ.index_zero List.In];tauto.
Qed.
Print Assumptions queue_validif_2176_in_view.
Theorem queue_validif_2185_in_view choices phase previous inputs states
 (view:QO.edge_view choices phase previous inputs states) :
 Store.acc (312%num) (QO.C.current_values (QO.view_state view)) = [::false;false] ->
 TE.vtyp (2185%num) (QO.view_types view)=Fuint 5 /\
 Store.acc (2185%num) (QO.C.current_values (QO.view_state view)) = DAC.fit (Fuint 5) (Store.acc (845%num) (QO.C.current_values (QO.view_state view))).
Proof.
 move=> Tail.
 apply (QZ.index_zero_validif_value choices phase [::] (QO.view_types view) (QO.C.current_values (QO.view_state view)) (2185%num) (312%num) (845%num) 5).
 - apply queue_operand_frontier_type. cbn[queue_operand_slot0_type_frontier List.In];tauto.
 - exact Tail.
 - apply queue_operand_frontier_type. cbn[queue_operand_slot0_type_frontier List.In];tauto.
 - apply (proj1 (List.Forall_forall _ _) (queue_operand_view_equations choices phase previous inputs states view)
 (@Snode VarOrder.T (2185%num) (@Evalidif VarOrder.T (QZ.index_zero (312%num)) (@Eref VarOrder.T (845%num))))).
 cbn[queue_operand_statements QZ.index_zero List.In];tauto.
Qed.
Print Assumptions queue_validif_2185_in_view.
Theorem queue_validif_2188_in_view choices phase previous inputs states
 (view:QO.edge_view choices phase previous inputs states) :
 Store.acc (312%num) (QO.C.current_values (QO.view_state view)) = [::false;false] ->
 TE.vtyp (2188%num) (QO.view_types view)=Fuint 5 /\
 Store.acc (2188%num) (QO.C.current_values (QO.view_state view)) = DAC.fit (Fuint 5) (Store.acc (842%num) (QO.C.current_values (QO.view_state view))).
Proof.
 move=> Tail.
 apply (QZ.index_zero_validif_value choices phase [::] (QO.view_types view) (QO.C.current_values (QO.view_state view)) (2188%num) (312%num) (842%num) 5).
 - apply queue_operand_frontier_type. cbn[queue_operand_slot0_type_frontier List.In];tauto.
 - exact Tail.
 - apply queue_operand_frontier_type. cbn[queue_operand_slot0_type_frontier List.In];tauto.
 - apply (proj1 (List.Forall_forall _ _) (queue_operand_view_equations choices phase previous inputs states view)
 (@Snode VarOrder.T (2188%num) (@Evalidif VarOrder.T (QZ.index_zero (312%num)) (@Eref VarOrder.T (842%num))))).
 cbn[queue_operand_statements QZ.index_zero List.In];tauto.
Qed.
Print Assumptions queue_validif_2188_in_view.
