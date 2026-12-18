From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBFlagTypes ITLBTypeQuery ITLBMissRefillLeaf ITLBRefillPairCone ValueFlowBitTargets ITLBMetaFlagCone ITLBMetaAccessHistory ITLBMetaFieldWidths TLBPackedFlagMath TLBAccessedBits TLBFlagLogic TLBValidBitMath NonzeroBand ITLBHitLaneValid ITLBHitSelectionCone ITLBHitMetadata ITLBMetadataLeaf ITLBRefillAccess ITLBHitRefillFlag.
Module ITLBHitSelection.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Lemma P6638:List.In (@Snode VarOrder.T (6638%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5765%num)) (@Eref VarOrder.T (7079%num)))) lo_module_0_stmts.
Proof. have B:all(fun j=>j<size lo_module_0_stmts)[::95420]. { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::95420]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|change(List.In lo_module_0_stmt_95420 [::lo_module_0_stmt_95420]); by left]. Qed.
Lemma P7063:List.In (@Snode VarOrder.T (7063%num) (@Eprim_binop VarOrder.T Bdshl (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (7065%num)))) lo_module_0_stmts.
Proof. have B:all(fun j=>j<size lo_module_0_stmts)[::95438]. { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::95438]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|change(List.In lo_module_0_stmt_95438 [::lo_module_0_stmt_95438]); by left]. Qed.
Lemma Q6638:ITLBTypeQuery.ITLBTypeQuery.checked 6638%num(Fuint 1)=true.
Proof. vm_compute; reflexivity. Qed.
Lemma Q7063:ITLBTypeQuery.ITLBTypeQuery.checked 7063%num(Fuint 4)=true.
Proof. vm_compute; reflexivity. Qed.
Lemma Q7079:ITLBTypeQuery.ITLBTypeQuery.checked 7079%num(Fuint 1)=true.
Proof. vm_compute; reflexivity. Qed.
Lemma Qlast hi lo:ITLBTypeQuery.ITLBTypeQuery.checked(ITLBHitLaneValid.ITLBHitLaneValid.last hi lo)(Fuint 1)=true.
Proof. destruct hi,lo; vm_compute; reflexivity. Qed.
Lemma input_wire:check_wire S.table S.base 5765%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma four (word:bits):size word = 4 ->exists a b c d,word=[::a;b;c;d].
Proof.
 destruct word as [|a[|b[|c[|d[|e tail]]]]]; simpl; intros H; try discriminate.
 exists a,b,c,d. reflexivity.
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Lemma lane_bit hi lo {choices phase previous sample states}(view:edge_view choices phase previous sample states):
 exists b,Store.acc(ITLBHitLaneValid.ITLBHitLaneValid.last hi lo)(lane_store view)=[::b].
Proof.
 apply(ActualEdgeSnapshot.ActualEdgeSnapshot.node_bit view _ _ (snode_is_pending _ _ _ (ITLBHitLaneValid.ITLBHitLaneValid.P_last hi lo))).
 exact(ITLBTypeQuery.ITLBTypeQuery.typed(ActualEdgeSnapshot.ActualEdgeSnapshot.snap view)_ (Fuint 1)(Qlast hi lo)).
Qed.
Theorem controls {choices phase previous sample states}(view:edge_view choices phase previous sample states):
 is_zero(Store.acc 6638%num(lane_store view))=false ->
 exists b0 b1 b2 b3,
 Store.acc 7088%num(lane_store view)=[::b0] /\ Store.acc 7089%num(lane_store view)=[::b1] /\
 Store.acc 7084%num(lane_store view)=[::b2] /\ Store.acc 7085%num(lane_store view)=[::b3] /\
 (b0 || b1 || b2 || b3)=true /\
 Store.acc 7062%num(lane_store view)=[::b0] /\ Store.acc 7061%num(lane_store view)=[::b1] /\
 Store.acc 7060%num(lane_store view)=[::b2] /\ Store.acc 7059%num(lane_store view)=[::b3].
Proof.
 move=> Live. have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have T6638:=ITLBTypeQuery.ITLBTypeQuery.typed Snap _ _ Q6638.
 have T7063:=ITLBTypeQuery.ITLBTypeQuery.typed Snap _ _ Q7063.
 have T7079:=ITLBTypeQuery.ITLBTypeQuery.typed Snap _ _ Q7079.
 have T5765:=wire Snap _ 1 input_wire.
 have[h H]:=ActualEdgeSnapshot.ActualEdgeSnapshot.node_bit view _ _ (snode_is_pending _ _ _ P6638)T6638.
 have Hit:Store.acc 6638%num(lane_store view)=[::true].
 { destruct h; first exact H. rewrite H in Live. discriminate Live. }
 have[b0 B0]:=lane_bit false false view. have[b1 B1]:=lane_bit false true view.
 have[b2 B2]:=lane_bit true false view. have[b3 B3]:=lane_bit true true view.
 have[NT[raw[Val Saved]]]:=view_nodes view _ _ (snode_is_pending _ _ _ P7063).
 have Len:size(Store.acc 7063%num(lane_store view)) = 4.
 { rewrite Saved -NT T7063 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have[v0[v1[v2[v3 Victim]]]]:=four _ Len.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(view_types view)(lane_store view)
 (ITLBHitSelectionCone.ITLBHitSelectionCone.frontier b0 b1 b2 b3 v0 v1 v2 v3).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,ITLBHitSelectionCone.ITLBHitSelectionCone.frontier.
   constructor; first exact(conj(ITLBTypeQuery.ITLBTypeQuery.typed Snap _ _ (Qlast false false))B0).
   constructor; first exact(conj(ITLBTypeQuery.ITLBTypeQuery.typed Snap _ _ (Qlast false true))B1).
   constructor; first exact(conj(ITLBTypeQuery.ITLBTypeQuery.typed Snap _ _ (Qlast true false))B2).
   constructor; first exact(conj(ITLBTypeQuery.ITLBTypeQuery.typed Snap _ _ (Qlast true true))B3).
   constructor; first exact(conj T6638 Hit).
   constructor; first exact(conj T7063 Victim). constructor. }
 have[_ OrWord]:=ITLBHitSelectionCone.ITLBHitSelectionCone.control_value b0 b1 b2 b3 v0 v1 v2 v3 view 7079%num(Fuint 1)([::b0 || b1 || b2 || b3])Front ltac:(unfold ITLBHitSelectionCone.ITLBHitSelectionCone.targets; by left).
 have[_ S0]:=ITLBHitSelectionCone.ITLBHitSelectionCone.control_value b0 b1 b2 b3 v0 v1 v2 v3 view 7062%num(Fuint 1)([::b0])Front ltac:(unfold ITLBHitSelectionCone.ITLBHitSelectionCone.targets; right; by left).
 have[_ S1]:=ITLBHitSelectionCone.ITLBHitSelectionCone.control_value b0 b1 b2 b3 v0 v1 v2 v3 view 7061%num(Fuint 1)([::b1])Front ltac:(unfold ITLBHitSelectionCone.ITLBHitSelectionCone.targets; right; right; by left).
 have[_ S2]:=ITLBHitSelectionCone.ITLBHitSelectionCone.control_value b0 b1 b2 b3 v0 v1 v2 v3 view 7060%num(Fuint 1)([::b2])Front ltac:(unfold ITLBHitSelectionCone.ITLBHitSelectionCone.targets; right; right; right; by left).
 have[_ S3]:=ITLBHitSelectionCone.ITLBHitSelectionCone.control_value b0 b1 b2 b3 v0 v1 v2 v3 view 7059%num(Fuint 1)([::b3])Front ltac:(unfold ITLBHitSelectionCone.ITLBHitSelectionCone.targets; right; right; right; right; by left).
 have[_ OrLive]:=NonzeroBand.NonzeroBand.operands choices phase[::](view_types view)(lane_store view)
 6638%num 5765%num 7079%num 1 1 T5765 T7079 (view_nodes view _ _ (snode_is_pending _ _ _ P6638))Live.
 rewrite OrWord in OrLive.
 have Any:(b0 || b1 || b2 || b3)=true.
 { destruct(b0 || b1 || b2 || b3); first reflexivity. discriminate OrLive. }
 exists b0,b1,b2,b3. exact(conj B0(conj B1(conj B2(conj B3(conj Any(conj S0(conj S1(conj S2 S3)))))))).
Qed.
Print Assumptions controls.
End ITLBHitSelection.
