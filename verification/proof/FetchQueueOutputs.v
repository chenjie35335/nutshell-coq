From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion ReferenceAddPathTypeMembers ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require ReferenceImmediateMuxSemantics.
From NutProof Require FetchQueueRingAlgebra.
Module FetchQueueOutputs.
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::(@Snode VarOrder.T (47972%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (47263%num)) (@Eref VarOrder.T (47261%num))));(@Snode VarOrder.T (48302%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (47259%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (48095%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (47972%num)) (@Eref VarOrder.T (48302%num))));(@Snode VarOrder.T (48094%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (47972%num)) (@Eref VarOrder.T (47259%num))));(@Snode VarOrder.T (47773%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (48095%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (47774%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (48094%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))].
Definition positions : seq nat := [::13771;13772;13773;13774;14140;14141].
Definition source_at position := reference_type_position_statement (Nat.div position 128,Nat.modulo position 128).
Lemma rows : nodes=map source_at positions. Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all(fun p=>ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position (Nat.div p 128,Nat.modulo p 128))positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma are_nodes : all(fun st=>match st with Snode _ _=>true|_=>false end)nodes=true. Proof. reflexivity. Qed.
Definition frontier head tail maybe : seq (VarOrder.T*(fgtyp*bits)) := [::(47263%num,(Fuint 2,from_nat 2 head));(47261%num,(Fuint 2,from_nat 2 tail));(47259%num,(Fuint 1,[::maybe]))].
Definition targets head tail maybe : seq (VarOrder.T*(fgtyp*bits)) := [::(47774%num,(Fuint 1,[::~~FetchQueueRingAlgebra.FetchQueueRingAlgebra.full head tail maybe]));(47773%num,(Fuint 1,[::~~FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty head tail maybe]))].
Lemma certificate head tail maybe : head<4 ->tail<4 ->
 all(fun target=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target target.1 target.2.1 target.2.2(ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier head tail maybe)nodes))(targets head tail maybe)=true.
Proof. intros Head Tail.
 destruct head as[|[|[|[|head]]]];try (change(head<0=true)in Head;rewrite ltn0 in Head;discriminate).
 all: destruct tail as[|[|[|[|tail]]]];try (change(tail<0=true)in Tail;rewrite ltn0 in Tail;discriminate).
 all: destruct maybe;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Lemma equations {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
Proof. apply List.Forall_forall. move=> st Member. have Node:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ are_nodes Member.
 rewrite rows in Member. apply List.in_map_iff in Member as[p[Same Member]]. have Valid:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
 destruct st;try discriminate. apply(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (Nat.div p 128,Nat.modulo p 128) _ _ Same Valid). Qed.
Theorem actual_control {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) head tail maybe id typ value :
 head<4 ->tail<4 ->
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier head tail maybe) ->
 List.In(id,(typ,value))(targets head tail maybe) ->
 TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ /\Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view)=value.
Proof. intros Head Tail Frontier Member.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate head tail maybe Head Tail)Member.
 exact(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound (frontier head tail maybe)nodes id typ value choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)Frontier(equations view)Check).
Qed.

Print Assumptions actual_control.
End FetchQueueOutputs.
