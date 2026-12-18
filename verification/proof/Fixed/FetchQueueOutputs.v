From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From firrtl Require Import LoFormalNodeEquations.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel TLBExecution ActualEdgeSnapshot ForwardNodes FetchQueueRingAlgebra.
Module FetchQueueOutputs.
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::(@Snode VarOrder.T (83440%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (82731%num)) (@Eref VarOrder.T (82729%num))));(@Snode VarOrder.T (83770%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (82727%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (83563%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (83440%num)) (@Eref VarOrder.T (83770%num))));(@Snode VarOrder.T (83562%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (83440%num)) (@Eref VarOrder.T (82727%num))));(@Snode VarOrder.T (83241%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (83563%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (83242%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (83562%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))].
Lemma checked:all (ForwardNodes.ForwardNodes.check_node ForwardNodes.ForwardNodes.dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition frontier head tail maybe : seq (VarOrder.T*(fgtyp*bits)) := [::(82731%num,(Fuint 2,from_nat 2 head));(82729%num,(Fuint 2,from_nat 2 tail));(82727%num,(Fuint 1,[::maybe]))].
Definition targets head tail maybe : seq (VarOrder.T*(fgtyp*bits)) := [::(83242%num,(Fuint 1,[::~~FetchQueueRingAlgebra.FetchQueueRingAlgebra.full head tail maybe]));(83241%num,(Fuint 1,[::~~FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty head tail maybe]))].
Lemma certificate head tail maybe : head<4 ->tail<4 ->
 all(fun target=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target target.1 target.2.1 target.2.2(ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier head tail maybe)nodes))(targets head tail maybe)=true.
Proof. intros Head Tail.
 destruct head as[|[|[|[|head]]]];try (change(head<0=true)in Head;rewrite ltn0 in Head;discriminate).
 all: destruct tail as[|[|[|[|tail]]]];try (change(tail<0=true)in Tail;rewrite ltn0 in Tail;discriminate).
 all: destruct maybe;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Theorem actual_control {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) head tail maybe id typ value :
 head<4 ->tail<4 ->
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)(frontier head tail maybe) ->
 List.In(id,(typ,value))(targets head tail maybe) ->
 TE.vtyp id(ActualFlatEdgeView.view_types view)=typ /\Store.acc id(ActualRegisterLane.lane_store view)=value.
Proof. intros Head Tail Frontier Member.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate head tail maybe Head Tail)Member.
 exact(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound (frontier head tail maybe)nodes id typ value choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)Frontier(ForwardNodes.ForwardNodes.equations (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) _ checked)Check).
Qed.

Print Assumptions actual_control.
End FetchQueueOutputs.
