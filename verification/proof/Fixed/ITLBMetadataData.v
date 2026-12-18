From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBFlagTypes ITLBTypeQuery ITLBMissRefillLeaf ITLBRefillPairCone ValueFlowBitTargets ITLBMetaFlagCone ITLBMetaAccessHistory ITLBMetaFieldWidths TLBPackedFlagMath TLBAccessedBits ITLBPackedAccess ITLBMetaAccessStep ActualWireNonzero ITLBRefillAccess ITLBHitRefillFlag.
Module ITLBMetadataData.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Lemma member_96576:List.In lo_module_0_stmt_96576 lo_module_0_stmts.
Proof. apply(selected_nth_member (@Sskip VarOrder.T) _ [::96576]); [move=> i H; simpl in H; destruct H as [<-|H]; [vm_compute; reflexivity|contradiction]|change(List.In lo_module_0_stmt_96576 [::lo_module_0_stmt_96576]); by left]. Qed.
Lemma member_96581:List.In lo_module_0_stmt_96581 lo_module_0_stmts.
Proof. apply(selected_nth_member (@Sskip VarOrder.T) _ [::96581]); [move=> i H; simpl in H; destruct H as [<-|H]; [vm_compute; reflexivity|contradiction]|change(List.In lo_module_0_stmt_96581 [::lo_module_0_stmt_96581]); by left]. Qed.
Lemma wire_5727:check_wire S.table S.base 5727%num 1.
Proof. vm_compute; reflexivity. Qed.
Lemma wire_5721:check_wire S.table S.base 5721%num 121.
Proof. vm_compute; reflexivity. Qed.
Lemma enable_path:chain S.table S.base regs 1 5727%num 5967%num [::96799;96463].
Proof. vm_compute; repeat split; reflexivity. Qed.
Lemma data_path:chain S.table S.base regs 121 5721%num 6024%num [::96802;96466].
Proof. vm_compute; repeat split; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem control {choices phase previous sample states}(view:edge_view choices phase previous sample states):
 Store.acc 5900%num(lane_store view)=C.fit(Fuint 1)(if is_zero(Store.acc 5881%num(lane_store view))then Store.acc 5727%num(lane_store view)else [::true]).
Proof.
 have Typ:=wire(ActualEdgeSnapshot.ActualEdgeSnapshot.snap view)5727%num 1 wire_5727.
 have[_ Word]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
 (view_types view)(lane_store view)5900%num _ (view_nodes view _ _ (snode_is_pending _ _ _ member_96576))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Word. rewrite Typ in Word.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal
 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Word.
 cbn[LoFirrtl.type_of_fexpr]in Word. rewrite Typ in Word.
 cbn[Nat.max Nat.sub]in Word. rewrite !zext0 in Word.
 rewrite Word. case:(is_zero(Store.acc 5881%num(lane_store view))); reflexivity.
Qed.
Theorem data {choices phase previous sample states}(view:edge_view choices phase previous sample states):
 Store.acc 5906%num(lane_store view)=C.fit(Fuint 121)(if is_zero(Store.acc 5881%num(lane_store view))then Store.acc 5721%num(lane_store view)else zeros 121).
Proof.
 have Typ:=wire(ActualEdgeSnapshot.ActualEdgeSnapshot.snap view)5721%num 121 wire_5721.
 have[_ Word]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
 (view_types view)(lane_store view)5906%num _ (view_nodes view _ _ (snode_is_pending _ _ _ member_96581))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Word. rewrite Typ in Word.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal
 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Word.
 cbn[LoFirrtl.type_of_fexpr]in Word. rewrite Typ in Word.
 cbn[Nat.max Nat.sub]in Word. rewrite !zext0 in Word.
 rewrite Word. case:(is_zero(Store.acc 5881%num(lane_store view))); reflexivity.
Qed.
Theorem good choices init start xs phase previous sample states(view:edge_view choices phase previous sample states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->is_zero(Store.acc 5900%num(lane_store view))=false ->
 TLBAccessedBits.TLBAccessedBits.entry_good(Store.acc 5906%num(lane_store view)).
Proof.
 move=> Init Trace Live. rewrite(control view)in Live. rewrite(data view).
 case Reset:(is_zero(Store.acc 5881%num(lane_store view)))in Live |- *.
 - have InputLive:=ITLBMetaAccessStep.ITLBMetaAccessStep.fit_live _ Live.
   have Enable:=ActualWireNonzero.ActualWireNonzero.upstream view 1 5727%num 5967%num [::96799;96463]enable_path InputLive.
   have Access:=ITLBPackedAccess.ITLBPackedAccess.accessed choices init start xs phase previous sample states view Init Trace Enable.
   have Packed:TLBAccessedBits.TLBAccessedBits.entry_good(Store.acc 6024%num(lane_store view)).
   { intros _. exact Access. }
   apply(TLBAccessedBits.TLBAccessedBits.fit_entry_good 121 _ Logic.eq_refl).
   rewrite(path_value(ActualEdgeSnapshot.ActualEdgeSnapshot.snap view)121 5721%num 6024%num [::96802;96466]data_path).
   exact(TLBAccessedBits.TLBAccessedBits.fit_entry_good 121 _ Logic.eq_refl Packed).
 - apply(TLBAccessedBits.TLBAccessedBits.fit_entry_good 121 _ Logic.eq_refl).
   exact TLBAccessedBits.TLBAccessedBits.zero_entry.
Qed.
Print Assumptions good.
End ITLBMetadataData.
