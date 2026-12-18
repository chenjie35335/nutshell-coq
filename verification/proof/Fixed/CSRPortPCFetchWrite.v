From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot ForwardNodes PCPortQueue
 CSRPortPCFetchTypes CSRPortPCFetchCells CSRPortPCFetchRead CSRPortPCFetchFrontier CSRPortPCFIFO CSRPortPCQueuePorts.
Module CSRPortPCFetchWrite.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 PCPortQueue.PCPortQueue CSRPortPCFetchRead.CSRPortPCFetchRead CSRPortPCFetchCells.CSRPortPCFetchCells
 CSRPortPCFetchFrontier.CSRPortPCFetchFrontier CSRPortPCFIFO.CSRPortPCFIFO.
Definition source z:=match z with Current=>81609%num|Predicted=>81607%num end.
Definition feed z:=match z with Current=>83768%num|Predicted=>83767%num end.
Definition cell z f:=match z,f with
 | Current,A=>PC0
 | Current,B=>PC1
 | Current,D=>PC2
 | Current,E=>PC3
 | Predicted,A=>PN0
 | Predicted,B=>PN1
 | Predicted,D=>PN2
 | Predicted,E=>PN3
 end.
Definition select_in z f:=match z,f with
 | Current,A=>83723%num
 | Current,B=>83722%num
 | Current,D=>83721%num
 | Current,E=>83720%num
 | Predicted,A=>83719%num
 | Predicted,B=>83718%num
 | Predicted,D=>83717%num
 | Predicted,E=>83716%num
 end.
Definition mux_in z f:=match z,f with
 | Current,A=>83194%num
 | Current,B=>83077%num
 | Current,D=>82960%num
 | Current,E=>82843%num
 | Predicted,A=>83191%num
 | Predicted,B=>83074%num
 | Predicted,D=>82957%num
 | Predicted,E=>82840%num
 end.
Definition invalid z f:=match z,f with
 | Current,A=>83195%num
 | Current,B=>83078%num
 | Current,D=>82961%num
 | Current,E=>82844%num
 | Predicted,A=>83192%num
 | Predicted,B=>83075%num
 | Predicted,D=>82958%num
 | Predicted,E=>82841%num
 end.

Lemma data_cell z f:reg (cell z f)=lane z f /\ width (cell z f)=39 /\
 body (cell z f)=@Emux VarOrder.T (@Eref VarOrder.T 81614%num)
   (@Eref VarOrder.T (invalid z f)) (@Eref VarOrder.T (mux_in z f)).
Proof. destruct z,f;repeat split. Qed.
Lemma feed_node z:ForwardNodes.ForwardNodes.check_node ForwardNodes.ForwardNodes.dictionary
  (@Snode VarOrder.T (feed z) (@Eref VarOrder.T (source z))).
Proof. destruct z;vm_compute;reflexivity. Qed.
Lemma select_node z f:ForwardNodes.ForwardNodes.check_node ForwardNodes.ForwardNodes.dictionary
  (@Snode VarOrder.T (select_in z f) (@Emux VarOrder.T (cond f 82731%num)
  (@Eref VarOrder.T (feed z)) (@Eref VarOrder.T (lane z f)))).
Proof. destruct z,f;vm_compute;reflexivity. Qed.
Lemma mux_node z f:ForwardNodes.ForwardNodes.check_node ForwardNodes.ForwardNodes.dictionary
  (@Snode VarOrder.T (mux_in z f) (@Emux VarOrder.T (@Eref VarOrder.T 83564%num)
  (@Eref VarOrder.T (select_in z f)) (@Eref VarOrder.T (lane z f)))).
Proof. destruct z,f;vm_compute;reflexivity. Qed.
Lemma width_source z : (source z,39) \in CSRPortPCFetchTypes.CSRPortPCFetchTypes.required.
Proof. destruct z;vm_compute;reflexivity. Qed.
Lemma width_feed z : (feed z,39) \in CSRPortPCFetchTypes.CSRPortPCFetchTypes.required.
Proof. destruct z;vm_compute;reflexivity. Qed.
Lemma width_select z f : (select_in z f,39) \in CSRPortPCFetchTypes.CSRPortPCFetchTypes.required.
Proof. destruct z,f;vm_compute;reflexivity. Qed.
Lemma width_lane z f : (lane z f,39) \in CSRPortPCFetchTypes.CSRPortPCFetchTypes.required.
Proof. destruct z,f;vm_compute;reflexivity. Qed.
Lemma width_mux z f : (mux_in z f,39) \in CSRPortPCFetchTypes.CSRPortPCFetchTypes.required.
Proof. destruct z,f;vm_compute;reflexivity. Qed.
Lemma width_invalid z f : (invalid z f,39) \in CSRPortPCFetchTypes.CSRPortPCFetchTypes.required.
Proof. destruct z,f;vm_compute;reflexivity. Qed.

Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base R.eval_module.
Lemma choice te s c l r: TE.vtyp l te=Fuint 39 ->TE.vtyp r te=Fuint 39 ->
 C.value (@Emux VarOrder.T c (@Eref VarOrder.T l) (@Eref VarOrder.T r)) s te=
 if is_zero (C.value c s te) then Store.acc r s else Store.acc l s.
Proof.
 move=> L0 R0. rewrite value_mux !value_ref. cbn [L.type_of_fexpr].
 rewrite L0 R0. change ((if ~~is_zero (C.value c s te) then zext 0 (Store.acc l s) else zext 0 (Store.acc r s))=
 if is_zero (C.value c s te) then Store.acc r s else Store.acc l s).
 rewrite !zext0. by case:(is_zero _).
Qed.
Section Pair.
Context {choices p0 p1 prev i0 s0 i1 s1}
 (v:edge_view choices p0 prev i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Local Notation te:=(view_types v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortPCFetchTypes.CSRPortPCFetchTypes.widths snap).
Lemma driver z f:Store.acc 2%num x=[::cold x] ->cold x=false ->
 Store.acc (lane z f) y=C.fit (Fuint 39) (Store.acc (mux_in z f) x).
Proof.
 move=> Bit Warm. have [Reg [Width Body]]:=data_cell z f.
 rewrite -Reg (carry w _ _ (view_root v)) (next v) Width Body
   (choice _ _ _ _ _ (wt _ _ (width_invalid z f)) (wt _ _ (width_mux z f))) value_ref.
 have R0:Store.acc 81614%num x=C.fit (Fuint 1) (Store.acc 2%num x):=path_value snap _ _ _ _ p81614.
 by rewrite R0 Bit Warm.
Qed.
Lemma effect z f g:Store.acc 2%num x=[::cold x] ->cold x=false ->
 Store.acc 82731%num x=index g ->
 Store.acc (lane z f) y=C.fit (Fuint 39)
  (if enq x && (index f==index g) then Store.acc (source z) x else Store.acc (lane z f) x).
Proof.
 move=> Bit Warm P.
 have [T A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (ForwardNodes.ForwardNodes.find_member _ (feed_node z))) Logic.eq_refl.
 have [U B]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (ForwardNodes.ForwardNodes.find_member _ (select_node z f))) Logic.eq_refl.
 have [W D0]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (ForwardNodes.ForwardNodes.find_member _ (mux_node z f))) Logic.eq_refl.
 have Target:=wt _ _ (width_lane z f).
 rewrite value_ref in A. cbn [L.type_of_fexpr] in T,A.
 rewrite (wt _ _ (width_source z)) in T A.
 rewrite (choice _ _ _ _ _ (wt _ _ (width_feed z)) Target) in B.
 rewrite (choice _ _ _ _ _ (wt _ _ (width_select z f)) Target) value_ref in D0.
 cbn [L.type_of_fexpr] in B,D0.
 rewrite (wt _ _ (width_feed z)) Target maxnn in B.
 rewrite (wt _ _ (width_select z f)) Target maxnn in D0.
 have H:=wt 82731%num 2 ltac:(vm_compute;reflexivity).
 have Eq:=equal_slot 82731%num f g H P.
 rewrite (driver z f Bit Warm).
 unfold enq,lane_store.
 rewrite D0 B A Eq.
 have [_ [word [_ Save]]]:=S.nodes snap _ _ (ForwardNodes.ForwardNodes.find_member _ m83564).
 cbn [L.type_of_fexpr] in Save.
 have [Tx _]:=S.nodes snap _ _ (ForwardNodes.ForwardNodes.find_member _ m83728).
 cbn [L.type_of_fexpr] in Tx. rewrite (wire snap _ _ t81802) (wire snap _ _ t81613) in Tx.
 rewrite Tx in Save.
 change (Store.acc 83564%num (C.current_values (view_state v))=C.fit (Fuint 1) word) in Save.
 rewrite Save (CSRPortPCQueuePorts.CSRPortPCQueuePorts.one word).
 case:(~~is_zero (C.fit (Fuint 1) word));case:(index f==index g);cbn [negb andb lsb is_zero];by rewrite !fitted_twice.
Qed.
End Pair.
Print Assumptions effect.
End CSRPortPCFetchWrite.
