From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBFlagTypes ITLBTypeQuery ITLBMissRefillLeaf ITLBRefillPairCone ValueFlowBitTargets ITLBMetaFlagCone ITLBRefillAccess ITLBHitRefillFlag.
Module ITLBMetaFlagAccess.

Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Definition body_0 : fexpr VarOrder.T := (@Eref VarOrder.T (6711%num)).
Lemma present_0:List.In (@Snode VarOrder.T 6710%num body_0)lo_module_0_stmts.
Proof.
 have Bound:all(fun i=>i<size lo_module_0_stmts)[::95875].
 { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts [::95875]).
 - move=> i M. exact(N.all_list_member _ _ _ _ Bound M).
 - change(List.In lo_module_0_stmt_95875 [::lo_module_0_stmt_95875]). by left.
Qed.
Lemma checked_0:ITLBTypeQuery.ITLBTypeQuery.checked 6710%num(Fuint 1)=true.
Proof. vm_compute; reflexivity. Qed.
Definition body_1 : fexpr VarOrder.T := (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (6999%num)) (@Eref VarOrder.T (6998%num))).
Lemma present_1:List.In (@Snode VarOrder.T 6649%num body_1)lo_module_0_stmts.
Proof.
 have Bound:all(fun i=>i<size lo_module_0_stmts)[::95524].
 { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts [::95524]).
 - move=> i M. exact(N.all_list_member _ _ _ _ Bound M).
 - change(List.In lo_module_0_stmt_95524 [::lo_module_0_stmt_95524]). by left.
Qed.
Lemma checked_1:ITLBTypeQuery.ITLBTypeQuery.checked 6649%num(Fuint 1)=true.
Proof. vm_compute; reflexivity. Qed.
Definition body_2 : fexpr VarOrder.T := (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (6707%num)) (@Econst VarOrder.T (Fuint 1) [:: false])).
Lemma present_2:List.In (@Snode VarOrder.T 6709%num body_2)lo_module_0_stmts.
Proof.
 have Bound:all(fun i=>i<size lo_module_0_stmts)[::95874].
 { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts [::95874]).
 - move=> i M. exact(N.all_list_member _ _ _ _ Bound M).
 - change(List.In lo_module_0_stmt_95874 [::lo_module_0_stmt_95874]). by left.
Qed.
Definition body_3 : fexpr VarOrder.T := (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (6000%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false])).
Lemma present_3:List.In (@Snode VarOrder.T 6708%num body_3)lo_module_0_stmts.
Proof.
 have Bound:all(fun i=>i<size lo_module_0_stmts)[::95877].
 { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts [::95877]).
 - move=> i M. exact(N.all_list_member _ _ _ _ Bound M).
 - change(List.In lo_module_0_stmt_95877 [::lo_module_0_stmt_95877]). by left.
Qed.
Definition body_4 : fexpr VarOrder.T := (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (6707%num)) (@Econst VarOrder.T (Fuint 1) [:: false])).
Lemma present_4:List.In (@Snode VarOrder.T 6705%num body_4)lo_module_0_stmts.
Proof.
 have Bound:all(fun i=>i<size lo_module_0_stmts)[::95879].
 { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts [::95879]).
 - move=> i M. exact(N.all_list_member _ _ _ _ Bound M).
 - change(List.In lo_module_0_stmt_95879 [::lo_module_0_stmt_95879]). by left.
Qed.
Lemma source_prefix word : nth false word 6=true ->
 exists a b c d e f rest,word=ITLBRefillPairCone.ITLBRefillPairCone.source_word a b c d e f rest.
Proof.
 destruct word as [|a [|b [|c [|d [|e [|f [|g rest]]]]]]]; simpl; try(intros H; discriminate H).
 intros H. subst g. exists a,b,c,d,e,f,rest. reflexivity.
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Lemma bit_0 {choices phase previous sample states} (view:edge_view choices phase previous sample states):exists b,Store.acc 6710%num(lane_store view)=[::b].
Proof. apply(ActualEdgeSnapshot.ActualEdgeSnapshot.node_bit view 6710%num body_0 (snode_is_pending _ _ _ present_0)).
exact(ITLBTypeQuery.ITLBTypeQuery.typed (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 6710%num(Fuint 1) checked_0).
Qed.
Lemma bit_1 {choices phase previous sample states} (view:edge_view choices phase previous sample states):exists b,Store.acc 6649%num(lane_store view)=[::b].
Proof. apply(ActualEdgeSnapshot.ActualEdgeSnapshot.node_bit view 6649%num body_1 (snode_is_pending _ _ _ present_1)).
exact(ITLBTypeQuery.ITLBTypeQuery.typed (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 6649%num(Fuint 1) checked_1).
Qed.
Lemma bit_2 {choices phase previous sample states} (view:edge_view choices phase previous sample states):exists b,Store.acc 6709%num(lane_store view)=[::b].
Proof. apply(ActualEdgeSnapshot.ActualEdgeSnapshot.node_bit view 6709%num body_2 (snode_is_pending _ _ _ present_2)).
have[Ty _]:=view_nodes view _ _ (snode_is_pending _ _ _ present_2). rewrite Ty. reflexivity.
Qed.
Lemma bit_3 {choices phase previous sample states} (view:edge_view choices phase previous sample states):exists b,Store.acc 6708%num(lane_store view)=[::b].
Proof. apply(ActualEdgeSnapshot.ActualEdgeSnapshot.node_bit view 6708%num body_3 (snode_is_pending _ _ _ present_3)).
have[Ty _]:=view_nodes view _ _ (snode_is_pending _ _ _ present_3). rewrite Ty. reflexivity.
Qed.
Lemma bit_4 {choices phase previous sample states} (view:edge_view choices phase previous sample states):exists b,Store.acc 6705%num(lane_store view)=[::b].
Proof. apply(ActualEdgeSnapshot.ActualEdgeSnapshot.node_bit view 6705%num body_4 (snode_is_pending _ _ _ present_4)).
have[Ty _]:=view_nodes view _ _ (snode_is_pending _ _ _ present_4). rewrite Ty. reflexivity.
Qed.
Lemma member st : List.In st ITLBMetaFlagCone.ITLBMetaFlagCone.nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite -ITLBMetaFlagCone.ITLBMetaFlagCone.selected.
 apply(selected_nth_member (@Sskip VarOrder.T) _ ITLBMetaFlagCone.ITLBMetaFlagCone.positions).
 move=> i M. exact(N.all_list_member _ _ _ _ ITLBMetaFlagCone.ITLBMetaFlagCone.bounds M).
Qed.
Lemma equations {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::](view_types view)(lane_store view))ITLBMetaFlagCone.ITLBMetaFlagCone.nodes.
Proof.
 apply List.Forall_forall. move=> st M.
 have Tag:=N.all_list_member _ _ _ _ ITLBMetaFlagCone.ITLBMetaFlagCone.tags M.
 have Present:=member st M. destruct st; try discriminate Tag.
 apply view_nodes. exact(snode_is_pending _ _ _ Present).
Qed.
Theorem accessed choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start xs previous ->
 is_zero(Store.acc 5966%num(lane_store view))=false -> nth false(Store.acc 5954%num(lane_store view))6=true.
Proof.
 move=> Init Trace Live.
 have[m M]:=bit_0 view. have[hit H]:=bit_1 view.
 have[clean C1]:=bit_2 view. have[idle I]:=bit_3 view. have[clean2 C2]:=bit_4 view.
 have HitAccess:=ITLBHitRefillFlag.ITLBHitRefillFlag.accessed choices init start xs phase previous sample states view Init Trace.
 have[a[b[c[d[e[f[r Hit]]]]]]]:=source_prefix _ HitAccess.
 have MissRep:exists g h i j k l t arbitrary,Store.acc 6690%num(lane_store view)=
   (if m then ITLBMetaFlagCone.ITLBMetaFlagCone.source_word g h i j k l t else arbitrary).
 { destruct m.
   - have MissAccess:=ITLBRefillAccess.ITLBRefillAccess.accessed choices init start xs phase previous sample states view Init Trace ltac:(rewrite M; reflexivity).
     have[g[h[i[j[k[l[t Eq]]]]]]]:=source_prefix _ MissAccess.
     exists g,h,i,j,k,l,t,[::]. exact Eq.
   - exists false,false,false,false,false,false,[::],(Store.acc 6690%num(lane_store view)). reflexivity. }
 have[g[h[i[j[k[l[t[arbitrary Miss]]]]]]]]:=MissRep.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(view_types view)(lane_store view)
 (ITLBMetaFlagCone.ITLBMetaFlagCone.frontier a b c d e f g h i j k l r t arbitrary m hit clean idle clean2).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,ITLBMetaFlagCone.ITLBMetaFlagCone.frontier.
   constructor; first (split; [ exact(ITLBTypeQuery.ITLBTypeQuery.typed Snap 6710%num(Fuint 1) checked_0) | exact M ]).
   constructor; first (split; [ exact(ITLBTypeQuery.ITLBTypeQuery.typed Snap 6649%num(Fuint 1) checked_1) | exact H ]).
   constructor; first (split; [ have[Ty _]:=view_nodes view _ _ (snode_is_pending _ _ _ present_2); rewrite Ty; reflexivity | exact C1 ]).
   constructor; first (split; [ have[Ty _]:=view_nodes view _ _ (snode_is_pending _ _ _ present_3); rewrite Ty; reflexivity | exact I ]).
   constructor; first (split; [ have[Ty _]:=view_nodes view _ _ (snode_is_pending _ _ _ present_4); rewrite Ty; reflexivity | exact C2 ]).
   constructor; first (split; [apply(ITLBTypeQuery.ITLBTypeQuery.typed Snap 6691%num(Fuint 8)); vm_compute; reflexivity | exact Hit ]).
   constructor; first (split; [apply(ITLBTypeQuery.ITLBTypeQuery.typed Snap 6690%num(Fuint 8)); vm_compute; reflexivity | exact Miss ]).
   constructor. }
 exact(ValueFlowBitTargets.ValueFlowBitTargets.checked_nonzero_bit_sound _ _ _ _ _ choices phase [::]
 (view_types view)(lane_store view) Front (equations view)
 (ITLBMetaFlagCone.ITLBMetaFlagCone.certificate a b c d e f g h i j k l r t arbitrary m hit clean idle clean2)Live).
Qed.
Print Assumptions accessed.
End ITLBMetaFlagAccess.
