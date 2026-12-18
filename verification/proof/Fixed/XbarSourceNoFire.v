From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts MscratchWriteOwnerZero.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot CheckerRows CheckerWiring.
Module XbarSourceNoFire.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Z := MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Definition positions := [::94976;94987].
Definition nodes : seq C.stmt := [::lo_module_0_stmt_94976;lo_module_0_stmt_94987].
Lemma selected : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = nodes.
Proof. vm_compute; reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute; reflexivity. Qed.
Lemma ready_path : chain S.table S.base regs 1 214%num 213%num [::102768].
Proof. vm_compute; reflexivity. Qed.
Lemma inner_path : chain S.table S.base regs 1 7198%num 7197%num [::95063].
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Lemma member st : List.In st nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite -selected. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i InList. exact (N.all_list_member _ _ _ _ bounds InList).
Qed.
Lemma zero_left {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) sink lhs rhs :
 List.In (@Snode VarOrder.T sink (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T lhs) (@Eref VarOrder.T rhs))) nodes ->
 is_zero (Store.acc lhs (lane_store view)) = true -> is_zero (Store.acc sink (lane_store view)) = true.
Proof.
 move=> Member Zero.
 have [_ Word] := P.node_legacy choices phase [::] (view_types view) (lane_store view) sink
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T lhs) (@Eref VarOrder.T rhs))
 (view_nodes view _ _ (snode_is_pending _ _ _ (member _ Member))) Logic.eq_refl.
 rewrite Word. apply Z.zero_fit. rewrite LoExpressionFacts.value_binary !P.value_ref.
 exact (Z.zero_band_left _ _ _ _ Zero).
Qed.
Theorem blocked {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 is_zero (Store.acc 213%num (lane_store view)) = true ->
 is_zero (Store.acc 7257%num (lane_store view)) = true.
Proof.
 move=> NoReady. have Snap := ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have Ready := path_value Snap 1 214%num 213%num [::102768] ready_path.
 have ReadyZero := Logic.eq_trans (f_equal is_zero Ready) (Z.zero_fit (Fuint 1) _ NoReady).
 have GateZero := zero_left view 7197%num 214%num 7273%num
 ltac:(unfold nodes; left; reflexivity) ReadyZero.
 have Inner := path_value Snap 1 7198%num 7197%num [::95063] inner_path.
 have InnerZero := Logic.eq_trans (f_equal is_zero Inner) (Z.zero_fit (Fuint 1) _ GateZero).
 exact (zero_left view 7257%num 7198%num 7268%num
 ltac:(unfold nodes; right; left; reflexivity) InnerZero).
Qed.
Print Assumptions blocked.
End XbarSourceNoFire.
