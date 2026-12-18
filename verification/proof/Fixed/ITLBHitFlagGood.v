From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBFlagTypes ITLBTypeQuery ITLBMissRefillLeaf ITLBRefillPairCone ValueFlowBitTargets ITLBMetaFlagCone ITLBMetaAccessHistory ITLBMetaFieldWidths TLBPackedFlagMath TLBAccessedBits TLBFlagLogic ITLBHitMetadata ITLBMetadataLeaf ITLBRefillAccess ITLBHitRefillFlag.
Module ITLBHitFlagGood.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Lemma P7051:List.In (@Snode VarOrder.T (7051%num) (@Eref VarOrder.T (7052%num))) lo_module_0_stmts.
Proof. have B:all(fun j=>j<size lo_module_0_stmts)[::95451]. { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::95451]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|change(List.In lo_module_0_stmt_95451 [::lo_module_0_stmt_95451]); by left]. Qed.
Lemma P7050:List.In (@Snode VarOrder.T (7050%num) (@Eref VarOrder.T (7051%num))) lo_module_0_stmts.
Proof. have B:all(fun j=>j<size lo_module_0_stmts)[::95452]. { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::95452]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|change(List.In lo_module_0_stmt_95452 [::lo_module_0_stmt_95452]); by left]. Qed.
Lemma P7049:List.In (@Snode VarOrder.T (7049%num) (@Eprim_unop VarOrder.T (Uextr 120 52) (@Eref VarOrder.T (7050%num)))) lo_module_0_stmts.
Proof. have B:all(fun j=>j<size lo_module_0_stmts)[::95454]. { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::95454]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|change(List.In lo_module_0_stmt_95454 [::lo_module_0_stmt_95454]); by left]. Qed.
Lemma P7048:List.In (@Snode VarOrder.T (7048%num) (@Eref VarOrder.T (7049%num))) lo_module_0_stmts.
Proof. have B:all(fun j=>j<size lo_module_0_stmts)[::95455]. { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::95455]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|change(List.In lo_module_0_stmt_95455 [::lo_module_0_stmt_95455]); by left]. Qed.
Lemma P7047:List.In (@Snode VarOrder.T (7047%num) (@Eref VarOrder.T (7048%num))) lo_module_0_stmts.
Proof. have B:all(fun j=>j<size lo_module_0_stmts)[::95456]. { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::95456]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|change(List.In lo_module_0_stmt_95456 [::lo_module_0_stmt_95456]); by left]. Qed.
Lemma P7030:List.In (@Snode VarOrder.T (7030%num) (@Eprim_unop VarOrder.T (Uextr 7 0) (@Eref VarOrder.T (7047%num)))) lo_module_0_stmts.
Proof. have B:all(fun j=>j<size lo_module_0_stmts)[::95457]. { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::95457]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|change(List.In lo_module_0_stmt_95457 [::lo_module_0_stmt_95457]); by left]. Qed.
Lemma P7029:List.In (@Snode VarOrder.T (7029%num) (@Eref VarOrder.T (7030%num))) lo_module_0_stmts.
Proof. have B:all(fun j=>j<size lo_module_0_stmts)[::95480]. { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::95480]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|change(List.In lo_module_0_stmt_95480 [::lo_module_0_stmt_95480]); by left]. Qed.
Lemma P7028:List.In (@Snode VarOrder.T (7028%num) (@Eref VarOrder.T (7029%num))) lo_module_0_stmts.
Proof. have B:all(fun j=>j<size lo_module_0_stmts)[::95481]. { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::95481]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|change(List.In lo_module_0_stmt_95481 [::lo_module_0_stmt_95481]); by left]. Qed.
Lemma Q7052:ITLBTypeQuery.ITLBTypeQuery.checked 7052%num(Fuint 121)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Q7051:ITLBTypeQuery.ITLBTypeQuery.checked 7051%num(Fuint 121)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Q7050:ITLBTypeQuery.ITLBTypeQuery.checked 7050%num(Fuint 121)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Q7049:ITLBTypeQuery.ITLBTypeQuery.checked 7049%num(Fuint 69)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Q7048:ITLBTypeQuery.ITLBTypeQuery.checked 7048%num(Fuint 69)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Q7047:ITLBTypeQuery.ITLBTypeQuery.checked 7047%num(Fuint 69)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Q7030:ITLBTypeQuery.ITLBTypeQuery.checked 7030%num(Fuint 8)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Q7029:ITLBTypeQuery.ITLBTypeQuery.checked 7029%num(Fuint 8)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma value_unary op e store te :C.value(@Eprim_unop VarOrder.T op e)store te=LoFirrtl.eunop_op op(LoFirrtl.type_of_fexpr e te)(C.value e store te).
Proof. unfold C.value. simpl. destruct(expression_without_memory_preserves_register_store e Store.empty store te)as[word Value]. rewrite Value. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem good choices init start xs phase previous sample states(view:edge_view choices phase previous sample states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->TLBAccessedBits.TLBAccessedBits.flag_good(Store.acc 7028%num(lane_store view)).
Proof.
 move=> Init Trace. have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have G7052:=ITLBHitMetadata.ITLBHitMetadata.good choices init start xs phase previous sample states view Init Trace.
 have T7052:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7052%num(Fuint 121)Q7052.
 have T7051:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7051%num(Fuint 121)Q7051.
 have T7050:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7050%num(Fuint 121)Q7050.
 have T7049:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7049%num(Fuint 69)Q7049.
 have T7048:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7048%num(Fuint 69)Q7048.
 have T7047:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7047%num(Fuint 69)Q7047.
 have T7030:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7030%num(Fuint 8)Q7030.
 have T7029:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7029%num(Fuint 8)Q7029.
 have G7051:=ITLBMetadataLeaf.ITLBMetadataLeaf.reference view 7051%num 7052%num(snode_is_pending _ _ _ P7051)T7052 G7052.
 have G7050:=ITLBMetadataLeaf.ITLBMetadataLeaf.reference view 7050%num 7051%num(snode_is_pending _ _ _ P7050)T7051 G7051.
 have[_ W7049]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
 (view_types view)(lane_store view)7049%num _ (view_nodes view _ _ (snode_is_pending _ _ _ P7049))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in W7049.
 rewrite value_unary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in W7049.
 cbn[LoFirrtl.eunop_op]in W7049.
 have G7049:TLBAccessedBits.TLBAccessedBits.flag_good(Store.acc 7049%num(lane_store view)).
 { rewrite W7049. exact(TLBFlagLogic.TLBFlagLogic.field_good _ G7050). }
 have[_ W7048]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
 (view_types view)(lane_store view)7048%num _ (view_nodes view _ _ (snode_is_pending _ _ _ P7048))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in W7048.
 rewrite T7049 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in W7048.
 have G7048:TLBAccessedBits.TLBAccessedBits.flag_good(Store.acc 7048%num(lane_store view)).
 { rewrite W7048. exact(TLBFlagLogic.TLBFlagLogic.fit_good 69 _ Logic.eq_refl G7049). }
 have[_ W7047]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
 (view_types view)(lane_store view)7047%num _ (view_nodes view _ _ (snode_is_pending _ _ _ P7047))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in W7047.
 rewrite T7048 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in W7047.
 have G7047:TLBAccessedBits.TLBAccessedBits.flag_good(Store.acc 7047%num(lane_store view)).
 { rewrite W7047. exact(TLBFlagLogic.TLBFlagLogic.fit_good 69 _ Logic.eq_refl G7048). }
 have[_ W7030]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
 (view_types view)(lane_store view)7030%num _ (view_nodes view _ _ (snode_is_pending _ _ _ P7030))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in W7030.
 rewrite value_unary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in W7030.
 cbn[LoFirrtl.eunop_op]in W7030.
 have G7030:TLBAccessedBits.TLBAccessedBits.flag_good(Store.acc 7030%num(lane_store view)).
 { rewrite W7030. exact(TLBFlagLogic.TLBFlagLogic.low_good _ G7047). }
 have[_ W7029]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
 (view_types view)(lane_store view)7029%num _ (view_nodes view _ _ (snode_is_pending _ _ _ P7029))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in W7029.
 rewrite T7030 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in W7029.
 have G7029:TLBAccessedBits.TLBAccessedBits.flag_good(Store.acc 7029%num(lane_store view)).
 { rewrite W7029. exact(TLBFlagLogic.TLBFlagLogic.fit_good 8 _ Logic.eq_refl G7030). }
 have[_ W7028]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
 (view_types view)(lane_store view)7028%num _ (view_nodes view _ _ (snode_is_pending _ _ _ P7028))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in W7028.
 rewrite T7029 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in W7028.
 have G7028:TLBAccessedBits.TLBAccessedBits.flag_good(Store.acc 7028%num(lane_store view)).
 { rewrite W7028. exact(TLBFlagLogic.TLBFlagLogic.fit_good 8 _ Logic.eq_refl G7029). }
 exact G7028.
Qed.
Print Assumptions good.
End ITLBHitFlagGood.
