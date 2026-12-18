From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBFlagTypes ITLBTypeQuery ITLBMissRefillLeaf ITLBRefillPairCone ValueFlowBitTargets ITLBMetaFlagCone ITLBMetaAccessHistory ITLBMetaFieldWidths TLBPackedFlagMath TLBAccessedBits TLBFlagLogic ITLBHitFlagGood ITLBHitFlagValid ITLBHitMetadataValid ITLBHitMetadata ITLBMetadataLeaf ITLBRefillAccess ITLBHitRefillFlag.
From NutFixed Require Import NonzeroBand ITLBHitAccessed ITLBDirtyTerm ITLBAccessedClauseCone.
Module ITLBNoHitWriteback.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Lemma P6649:List.In (@Snode VarOrder.T (6649%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (6999%num)) (@Eref VarOrder.T (6998%num)))) lo_module_0_stmts.
Proof. have B:all(fun j=>j<size lo_module_0_stmts)[::95524]. { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::95524]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|change(List.In lo_module_0_stmt_95524 [::lo_module_0_stmt_95524]); by left]. Qed.
Lemma P6999:List.In (@Snode VarOrder.T (6999%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (7004%num)) (@Eref VarOrder.T (7003%num)))) lo_module_0_stmts.
Proof. have B:all(fun j=>j<size lo_module_0_stmts)[::95517]. { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::95517]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|change(List.In lo_module_0_stmt_95517 [::lo_module_0_stmt_95517]); by left]. Qed.
Lemma P7004:List.In (@Snode VarOrder.T (7004%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (6638%num)) (@Eref VarOrder.T (7021%num)))) lo_module_0_stmts.
Proof. have B:all(fun j=>j<size lo_module_0_stmts)[::95497]. { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::95497]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|change(List.In lo_module_0_stmt_95497 [::lo_module_0_stmt_95497]); by left]. Qed.
Lemma Q6999:ITLBTypeQuery.ITLBTypeQuery.checked 6999%num(Fuint 1)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Q6998:ITLBTypeQuery.ITLBTypeQuery.checked 6998%num(Fuint 1)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Q7004:ITLBTypeQuery.ITLBTypeQuery.checked 7004%num(Fuint 1)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Q7003:ITLBTypeQuery.ITLBTypeQuery.checked 7003%num(Fuint 1)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Q6638:ITLBTypeQuery.ITLBTypeQuery.checked 6638%num(Fuint 1)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Q7021:ITLBTypeQuery.ITLBTypeQuery.checked 7021%num(Fuint 1)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Q7028:ITLBTypeQuery.ITLBTypeQuery.checked 7028%num(Fuint 8)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Q7022:ITLBTypeQuery.ITLBTypeQuery.checked 7022%num(Fuint 1)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma eight_A(word:bits):size word = 8 ->nth false word 6=true ->
 exists a b c d e f g,word=[::a;b;c;d;e;f;true;g].
Proof.
 destruct word as [|a[|b[|c[|d[|e[|f[|g[|h[|i tail]]]]]]]]]; simpl; move=> Len Bit; try discriminate.
 subst g. exists a,b,c,d,e,f,h. reflexivity.
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem absent choices init start xs phase previous sample states(view:edge_view choices phase previous sample states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->is_zero(Store.acc 6649%num(lane_store view))=true.
Proof.
 move=> Init Trace. case Live:(is_zero(Store.acc 6649%num(lane_store view))); first reflexivity.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have T6999:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 6999%num(Fuint 1)Q6999.
 have T6998:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 6998%num(Fuint 1)Q6998.
 have T7004:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7004%num(Fuint 1)Q7004.
 have T7003:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7003%num(Fuint 1)Q7003.
 have T6638:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 6638%num(Fuint 1)Q6638.
 have T7021:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7021%num(Fuint 1)Q7021.
 have T7028:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7028%num(Fuint 8)Q7028.
 have T7022:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7022%num(Fuint 1)Q7022.
 have[Live6999 _]:=NonzeroBand.NonzeroBand.operands choices phase[::](view_types view)(lane_store view)6649%num 6999%num 6998%num 1 1 T6999 T6998(view_nodes view _ _ (snode_is_pending _ _ _ P6649))Live.
 have[Live7004 _]:=NonzeroBand.NonzeroBand.operands choices phase[::](view_types view)(lane_store view)6999%num 7004%num 7003%num 1 1 T7004 T7003(view_nodes view _ _ (snode_is_pending _ _ _ P6999))Live6999.
 have[Hit ClauseLive]:=NonzeroBand.NonzeroBand.operands choices phase[::](view_types view)(lane_store view)7004%num 6638%num 7021%num 1 1 T6638 T7021(view_nodes view _ _ (snode_is_pending _ _ _ P7004))Live7004.
 have Access:=ITLBHitAccessed.ITLBHitAccessed.accessed choices init start xs phase previous sample states view Init Trace Hit.
 have[NT[raw[Value Saved]]]:=view_nodes view _ _ (snode_is_pending _ _ _ ITLBHitFlagGood.ITLBHitFlagGood.P7028).
 have Len:size(Store.acc 7028%num(lane_store view)) = 8.
 { rewrite Saved -NT T7028 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have[a[b[c[d[e[f[rest Flag]]]]]]]:=eight_A _ Len Access.
 have Dirty:=ITLBDirtyTerm.ITLBDirtyTerm.actual choices init start xs phase previous sample states view Init Trace.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(view_types view)(lane_store view)
 (ITLBAccessedClauseCone.ITLBAccessedClauseCone.frontier a b c d e f rest).
 { constructor; first exact(conj T7028 Flag). constructor; first exact(conj T7022 Dirty). constructor. }
 have[_ Empty]:=ITLBAccessedClauseCone.ITLBAccessedClauseCone.control_value a b c d e f rest view 7021%num(Fuint 1)[::false]Front ltac:(unfold ITLBAccessedClauseCone.ITLBAccessedClauseCone.targets; by left).
 rewrite Empty in ClauseLive. discriminate ClauseLive.
Qed.
Print Assumptions absent.
End ITLBNoHitWriteback.
