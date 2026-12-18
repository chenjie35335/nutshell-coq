From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From firrtl Require Import LoFormalNodeEquations.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel TLBExecution ActualEdgeSnapshot ForwardNodes FetchQueueRingAlgebra.
Module FetchQueueControl.
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::(@Snode VarOrder.T (83440%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (82731%num)) (@Eref VarOrder.T (82729%num))));(@Snode VarOrder.T (83770%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (82727%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (83563%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (83440%num)) (@Eref VarOrder.T (83770%num))));(@Snode VarOrder.T (83562%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (83440%num)) (@Eref VarOrder.T (82727%num))));(@Snode VarOrder.T (83728%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (81802%num)) (@Eref VarOrder.T (81613%num))));(@Snode VarOrder.T (83568%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (81533%num)) (@Eref VarOrder.T (81784%num))));(@Snode VarOrder.T (83729%num) (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (82731%num)) (@Econst VarOrder.T (Fuint 1) [:: true])));(@Snode VarOrder.T (83571%num) (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (83729%num))));(@Snode VarOrder.T (83564%num) (@Eref VarOrder.T (83728%num)));(@Snode VarOrder.T (83444%num) (@Emux VarOrder.T (@Eref VarOrder.T (83564%num)) (@Eref VarOrder.T (83571%num)) (@Eref VarOrder.T (82731%num))));(@Snode VarOrder.T (83569%num) (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (82729%num)) (@Econst VarOrder.T (Fuint 1) [:: true])));(@Snode VarOrder.T (83567%num) (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (83569%num))));(@Snode VarOrder.T (83566%num) (@Eref VarOrder.T (83568%num)));(@Snode VarOrder.T (83443%num) (@Emux VarOrder.T (@Eref VarOrder.T (83566%num)) (@Eref VarOrder.T (83567%num)) (@Eref VarOrder.T (82729%num))));(@Snode VarOrder.T (83565%num) (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (83564%num)) (@Eref VarOrder.T (83566%num))));(@Snode VarOrder.T (83442%num) (@Emux VarOrder.T (@Eref VarOrder.T (83565%num)) (@Eref VarOrder.T (83564%num)) (@Eref VarOrder.T (82727%num))));(@Snode VarOrder.T (83241%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (83563%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (83242%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (83562%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (82730%num) (@Emux VarOrder.T (@Eref VarOrder.T (81531%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (83444%num))));(@Snode VarOrder.T (82728%num) (@Emux VarOrder.T (@Eref VarOrder.T (81531%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (83443%num))));(@Snode VarOrder.T (82726%num) (@Emux VarOrder.T (@Eref VarOrder.T (81531%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (83442%num))))].
Lemma checked:all (ForwardNodes.ForwardNodes.check_node ForwardNodes.ForwardNodes.dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition frontier head tail maybe valid ready flush : seq (VarOrder.T*(fgtyp*bits)) := [::
(82731%num,(Fuint 2,from_nat 2 head));(82729%num,(Fuint 2,from_nat 2 tail));(82727%num,(Fuint 1,[::maybe]));
(81531%num,(Fuint 1,[::flush]));(81613%num,(Fuint 1,[::valid]));(81533%num,(Fuint 1,[::ready]));
(81802%num,(Fuint 1,[::~~FetchQueueRingAlgebra.FetchQueueRingAlgebra.full head tail maybe]));(81784%num,(Fuint 1,[::~~FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty head tail maybe]))].
Definition targets head tail maybe valid ready flush : seq (VarOrder.T*(fgtyp*bits)) := [::
(83242%num,(Fuint 1,[::~~FetchQueueRingAlgebra.FetchQueueRingAlgebra.full head tail maybe]));(83241%num,(Fuint 1,[::~~FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty head tail maybe]));
(82730%num,(Fuint 2,from_nat 2(FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next false flush head(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid))));
(82728%num,(Fuint 2,from_nat 2(FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next false flush tail(FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready))));
(82726%num,(Fuint 1,[::FetchQueueRingAlgebra.FetchQueueRingAlgebra.full_next false flush maybe(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)(FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready)]))].
Lemma certificate head tail maybe valid ready flush : head<4 ->tail<4 ->
 all(fun target=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target target.1 target.2.1 target.2.2(ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier head tail maybe valid ready flush)nodes))(targets head tail maybe valid ready flush)=true.
Proof. intros Head Tail.
 destruct head as[|[|[|[|head]]]];try (change(head<0=true)in Head;rewrite ltn0 in Head;discriminate).
 all: destruct tail as[|[|[|[|tail]]]];try (change(tail<0=true)in Tail;rewrite ltn0 in Tail;discriminate).
 all: destruct maybe,valid,ready,flush;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Theorem actual_control {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) head tail maybe valid ready flush id typ value :
 head<4 ->tail<4 ->
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)(frontier head tail maybe valid ready flush) ->
 List.In(id,(typ,value))(targets head tail maybe valid ready flush) ->
 TE.vtyp id(ActualFlatEdgeView.view_types view)=typ /\Store.acc id(ActualRegisterLane.lane_store view)=value.
Proof. intros Head Tail Frontier Member.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate head tail maybe valid ready flush Head Tail)Member.
 exact(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound (frontier head tail maybe valid ready flush)nodes id typ value choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)Frontier(ForwardNodes.ForwardNodes.equations (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) _ checked)Check).
Qed.

Print Assumptions actual_control.
End FetchQueueControl.
