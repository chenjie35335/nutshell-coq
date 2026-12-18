From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot CheckerRows CheckerWiring
 CSRPortIFUCacheTypes CSRPortIFUCacheStateBits.
Module CSRPortIFUCacheNotReady.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module T := ValueFlowTypedTargets.ValueFlowTypedTargets.
Definition positions := [::96938].
Definition nodes : seq C.stmt := [::lo_module_0_stmt_96938].
Definition frontier (a b c:bool) := [::(5591%num,(Fuint 3,[::a;b;c]))].
Lemma selected : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = nodes.
Proof. vm_compute; reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute; reflexivity. Qed.
Lemma route : chain S.table S.base regs 1 187%num 5597%num [::97001].
Proof. vm_compute; reflexivity. Qed.
Lemma certificate a b c : T.check_typed_value_target 5597%num (Fuint 1) [::is_zero [::a;b;c]]
 (V.run_value_flow (frontier a b c) nodes) = true.
Proof. destruct a,b,c; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp R.eval_module.
Lemma member st : List.In st nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite -selected. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i InList. exact (N.all_list_member _ _ _ _ bounds InList).
Qed.
Theorem actual choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 is_zero (Store.acc 5591%num (lane_store view)) = false ->
 Store.acc 187%num (lane_store view) = [::false].
Proof.
 move=> Init Trace Busy.
 have [a [b [c State]]] := CSRPortIFUCacheStateBits.CSRPortIFUCacheStateBits.current
 choices init start xs phase previous sample states view Init Trace.
 have Snap := ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have Front : V.frontier_facts (view_types view) (lane_store view) (frontier a b c).
 { unfold V.frontier_facts,frontier. constructor; last constructor. split.
   - exact (CSRPortIFUCacheTypes.CSRPortIFUCacheTypes.typed Snap 5591%num (Fuint 3)
     ltac:(unfold CSRPortIFUCacheTypes.CSRPortIFUCacheTypes.targets; by left)).
   - exact State. }
 have Equations : List.Forall (V.actual_node_equation choices phase [::]
 (view_types view) (lane_store view)) nodes.
 { constructor; last constructor.
   exact (view_nodes view 5597%num
   (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T 5591%num)
    (@Econst VarOrder.T (Fuint 3) [::false;false;false]))
   (snode_is_pending _ _ _ (member _ ltac:(unfold nodes; left; reflexivity)))). }
 have [_ Word] := T.checked_typed_value_target_sound _ _ _ _ _ choices phase [::]
 (view_types view) (lane_store view) Front Equations (certificate a b c).
 rewrite State in Busy. rewrite Busy in Word.
 have Link := path_value Snap 1 187%num 5597%num [::97001] route.
 exact (Logic.eq_trans Link (f_equal (C.fit (Fuint 1)) Word)).
Qed.
Print Assumptions actual.
End CSRPortIFUCacheNotReady.
