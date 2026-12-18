From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot CheckerRows.
Module XbarSourceSelection.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition fields : seq (VarOrder.T*nat) := [::(7196%num,2);(7258%num,2)].
Definition positions := [::94998;95010].
Definition nodes : seq C.stmt := [::lo_module_0_stmt_94998;lo_module_0_stmt_95010].
Lemma selected : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = nodes.
Proof. vm_compute; reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute; reflexivity. Qed.
Lemma wires : all (fun p=>check_wire S.table S.base p.1 p.2) fields.
Proof. vm_compute; reflexivity. Qed.
Lemma mux2 condition left right store te :
 LoFirrtl.type_of_fexpr left te = Fuint 2 -> LoFirrtl.type_of_fexpr right te = Fuint 2 ->
 C.value (@Emux VarOrder.T condition left right) store te =
 if is_zero (C.value condition store te) then C.value right store te else C.value left store te.
Proof.
 move=> Left Right. rewrite P.value_mux Left Right.
 change ((if ~~ is_zero (C.value condition store te) then zext 0 (C.value left store te)
 else zext 0 (C.value right store te)) =
 if is_zero (C.value condition store te) then C.value right store te else C.value left store te).
 rewrite !zext0. by case:(is_zero _).
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Lemma member st : List.In st nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite -selected. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i InList. exact (N.all_list_member _ _ _ _ bounds InList).
Qed.
Lemma typed {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) id :
 List.In (id,2) fields -> TE.vtyp id (view_types view) = Fuint 2.
Proof.
 move=> Member. exact (wire (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) id 2
 (N.all_list_member _ _ _ _ wires Member)).
Qed.
Lemma chosen_member : List.In (@Snode VarOrder.T 7246%num
 (@Emux VarOrder.T (@Eref VarOrder.T 7257%num) (@Eref VarOrder.T 7258%num) (@Eref VarOrder.T 7196%num))) nodes.
Proof. unfold nodes; left; reflexivity. Qed.
Lemma next_member : List.In (@Snode VarOrder.T 7195%num
 (@Emux VarOrder.T (@Eref VarOrder.T 7245%num) (@Eref VarOrder.T 7246%num) (@Eref VarOrder.T 7196%num))) nodes.
Proof. unfold nodes; right; left; reflexivity. Qed.
Theorem actual {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 TE.vtyp 7195%num (view_types view) = Fuint 2 /\
 Store.acc 7195%num (lane_store view) = C.fit (Fuint 2)
 (if is_zero (Store.acc 7245%num (lane_store view)) then Store.acc 7196%num (lane_store view)
 else if is_zero (Store.acc 7257%num (lane_store view)) then Store.acc 7196%num (lane_store view)
 else Store.acc 7258%num (lane_store view)).
Proof.
 have Old := typed view 7196%num ltac:(unfold fields; by left).
 have Chosen := typed view 7258%num ltac:(unfold fields; right; left; reflexivity).
 have [TypeSel ValueSel] := P.node_legacy choices phase [::] (view_types view) (lane_store view) 7246%num
 (@Emux VarOrder.T (@Eref VarOrder.T 7257%num) (@Eref VarOrder.T 7258%num) (@Eref VarOrder.T 7196%num))
 (view_nodes view _ _ (snode_is_pending _ _ _ (member _ chosen_member))) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in TypeSel,ValueSel. rewrite Chosen Old in TypeSel,ValueSel.
 change (TE.vtyp 7246%num (view_types view) = Fuint 2) in TypeSel.
 rewrite (mux2 (@Eref VarOrder.T 7257%num) (@Eref VarOrder.T 7258%num) (@Eref VarOrder.T 7196%num) (lane_store view) (view_types view) Chosen Old) !P.value_ref in ValueSel.
 change (Store.acc 7246%num (lane_store view) = C.fit (Fuint 2)
 (if is_zero (Store.acc 7257%num (lane_store view)) then Store.acc 7196%num (lane_store view)
 else Store.acc 7258%num (lane_store view))) in ValueSel.
 have [TypeNext ValueNext] := P.node_legacy choices phase [::] (view_types view) (lane_store view) 7195%num
 (@Emux VarOrder.T (@Eref VarOrder.T 7245%num) (@Eref VarOrder.T 7246%num) (@Eref VarOrder.T 7196%num))
 (view_nodes view _ _ (snode_is_pending _ _ _ (member _ next_member))) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in TypeNext,ValueNext. rewrite TypeSel Old in TypeNext,ValueNext.
 change (TE.vtyp 7195%num (view_types view) = Fuint 2) in TypeNext.
 rewrite (mux2 (@Eref VarOrder.T 7245%num) (@Eref VarOrder.T 7246%num) (@Eref VarOrder.T 7196%num) (lane_store view) (view_types view) TypeSel Old) !P.value_ref in ValueNext.
 split; first exact TypeNext.
 rewrite ValueSel in ValueNext.
 case Idle:(is_zero (Store.acc 7245%num (lane_store view))) in ValueNext |- *; first exact ValueNext.
 rewrite P.fit_idempotent in ValueNext. exact ValueNext.
Qed.
Print Assumptions actual.
End XbarSourceSelection.
