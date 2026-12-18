From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBFlagTypes ITLBTypeQuery ITLBMissRefillLeaf ITLBRefillPairCone ValueFlowBitTargets ITLBMetaFlagCone ITLBMetaAccessHistory ITLBMetaFieldWidths TLBPackedFlagMath ITLBRefillAccess ITLBHitRefillFlag.
Module ITLBPackedAccess.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Definition positions:seq nat:=[::95905;95906;95907;95908;95909].
Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_95905;lo_module_0_stmt_95906;lo_module_0_stmt_95907;lo_module_0_stmt_95908;lo_module_0_stmt_95909].
Lemma selected:map(nth (@Sskip VarOrder.T)lo_module_0_stmts)positions=nodes.
Proof. vm_compute; reflexivity. Qed.
Lemma bounds:all(fun i=>i<size lo_module_0_stmts)positions.
Proof. vm_compute; reflexivity. Qed.
Lemma member st:List.In st nodes ->List.In st lo_module_0_stmts.
Proof. rewrite -selected. apply(selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i M. exact(N.all_list_member _ _ _ _ bounds M). Qed.
Lemma wire_5955:check_wire S.table S.base 5955%num 8.
Proof. vm_compute; reflexivity. Qed.
Lemma wire_5953:check_wire S.table S.base 5953%num 20.
Proof. vm_compute; reflexivity. Qed.
Lemma wire_5951:check_wire S.table S.base 5951%num 32.
Proof. vm_compute; reflexivity. Qed.
Lemma wire_5961:check_wire S.table S.base 5961%num 27.
Proof. vm_compute; reflexivity. Qed.
Lemma wire_5959:check_wire S.table S.base 5959%num 16.
Proof. vm_compute; reflexivity. Qed.
Lemma wire_5957:check_wire S.table S.base 5957%num 18.
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem accessed choices init start xs phase previous sample states(view:edge_view choices phase previous sample states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->is_zero(Store.acc 5967%num(lane_store view))=false ->
 nth false(Store.acc 6024%num(lane_store view))58=true.
Proof.
 move=> Init Trace Live. have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have T5955:=wire Snap 5955%num 8 wire_5955.
 have T5953:=wire Snap 5953%num 20 wire_5953.
 have T5951:=wire Snap 5951%num 32 wire_5951.
 have T5961:=wire Snap 5961%num 27 wire_5961.
 have T5959:=wire Snap 5959%num 16 wire_5959.
 have T5957:=wire Snap 5957%num 18 wire_5957.
 have Present6688:List.In(@Snode VarOrder.T 6688%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 5955%num)(@Eref VarOrder.T 5953%num)))lo_module_0_stmts.
 { apply member. unfold nodes. by left. }
 have Pending6688:=snode_is_pending _ _ _ Present6688.
 have[T6688 _]:=view_nodes view _ _ Pending6688.
 cbn[LoFirrtl.type_of_fexpr]in T6688. rewrite T5955 T5953 in T6688.
 have[_ W6688]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
  (view_types view)(lane_store view)6688%num _ (view_nodes view _ _ Pending6688)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in W6688. rewrite T5955 T5953 in W6688.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in W6688.
 cbn[LoFirrtl.type_of_fexpr]in W6688. rewrite T5955 T5953 in W6688.
 cbn[LoFirrtl.ebinop_op]in W6688.
 have Present6685:List.In(@Snode VarOrder.T 6685%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 6688%num)(@Eref VarOrder.T 5951%num)))lo_module_0_stmts.
 { apply member. unfold nodes. right; by left. }
 have Pending6685:=snode_is_pending _ _ _ Present6685.
 have[T6685 _]:=view_nodes view _ _ Pending6685.
 cbn[LoFirrtl.type_of_fexpr]in T6685. rewrite T6688 T5951 in T6685.
 have[_ W6685]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
  (view_types view)(lane_store view)6685%num _ (view_nodes view _ _ Pending6685)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in W6685. rewrite T6688 T5951 in W6685.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in W6685.
 cbn[LoFirrtl.type_of_fexpr]in W6685. rewrite T6688 T5951 in W6685.
 cbn[LoFirrtl.ebinop_op]in W6685.
 have Present6687:List.In(@Snode VarOrder.T 6687%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 5961%num)(@Eref VarOrder.T 5959%num)))lo_module_0_stmts.
 { apply member. unfold nodes. right; right; by left. }
 have Pending6687:=snode_is_pending _ _ _ Present6687.
 have[T6687 _]:=view_nodes view _ _ Pending6687.
 cbn[LoFirrtl.type_of_fexpr]in T6687. rewrite T5961 T5959 in T6687.
 have[_ W6687]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
  (view_types view)(lane_store view)6687%num _ (view_nodes view _ _ Pending6687)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in W6687. rewrite T5961 T5959 in W6687.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in W6687.
 cbn[LoFirrtl.type_of_fexpr]in W6687. rewrite T5961 T5959 in W6687.
 cbn[LoFirrtl.ebinop_op]in W6687.
 have Present6686:List.In(@Snode VarOrder.T 6686%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 6687%num)(@Eref VarOrder.T 5957%num)))lo_module_0_stmts.
 { apply member. unfold nodes. right; right; right; by left. }
 have Pending6686:=snode_is_pending _ _ _ Present6686.
 have[T6686 _]:=view_nodes view _ _ Pending6686.
 cbn[LoFirrtl.type_of_fexpr]in T6686. rewrite T6687 T5957 in T6686.
 have[_ W6686]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
  (view_types view)(lane_store view)6686%num _ (view_nodes view _ _ Pending6686)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in W6686. rewrite T6687 T5957 in W6686.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in W6686.
 cbn[LoFirrtl.type_of_fexpr]in W6686. rewrite T6687 T5957 in W6686.
 cbn[LoFirrtl.ebinop_op]in W6686.
 have Present6024:List.In(@Snode VarOrder.T 6024%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 6686%num)(@Eref VarOrder.T 6685%num)))lo_module_0_stmts.
 { apply member. unfold nodes. right; right; right; right; by left. }
 have Pending6024:=snode_is_pending _ _ _ Present6024.
 have[T6024 _]:=view_nodes view _ _ Pending6024.
 cbn[LoFirrtl.type_of_fexpr]in T6024. rewrite T6686 T6685 in T6024.
 have[_ W6024]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
  (view_types view)(lane_store view)6024%num _ (view_nodes view _ _ Pending6024)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in W6024. rewrite T6686 T6685 in W6024.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in W6024.
 cbn[LoFirrtl.type_of_fexpr]in W6024. rewrite T6686 T6685 in W6024.
 cbn[LoFirrtl.ebinop_op]in W6024.
 rewrite W6024 W6685 W6688.
 apply(TLBPackedFlagMath.TLBPackedFlagMath.accessed).
 - exact(ITLBMetaFieldWidths.ITLBMetaFieldWidths.current true choices init start xs phase previous sample states view Init Trace).
 - exact(ITLBMetaFieldWidths.ITLBMetaFieldWidths.current false choices init start xs phase previous sample states view Init Trace).
 - exact(ITLBMetaAccessHistory.ITLBMetaAccessHistory.current choices init start xs phase previous sample states view Init Trace Live).
Qed.
Print Assumptions accessed.
End ITLBPackedAccess.
