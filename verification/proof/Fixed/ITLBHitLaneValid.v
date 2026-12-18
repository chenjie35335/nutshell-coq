From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBFlagTypes ITLBTypeQuery ITLBMissRefillLeaf ITLBRefillPairCone ValueFlowBitTargets ITLBMetaFlagCone ITLBMetaAccessHistory ITLBMetaFieldWidths TLBPackedFlagMath TLBAccessedBits TLBFlagLogic TLBValidBitMath NonzeroBand ITLBHitMetadata ITLBMetadataLeaf ITLBRefillAccess ITLBHitRefillFlag.
Module ITLBHitLaneValid.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Definition inputid(hi lo:bool):VarOrder.T:=if hi then(if lo then 5753%num else 5754%num)else(if lo then 5755%num else 5756%num).
Definition r121(hi lo:bool):VarOrder.T:=if hi then(if lo then 7113%num else 7137%num)else(if lo then 7161%num else 7189%num).
Definition flag(hi lo:bool):VarOrder.T:=if hi then(if lo then 7112%num else 7136%num)else(if lo then 7160%num else 7188%num).
Definition r8a(hi lo:bool):VarOrder.T:=if hi then(if lo then 7111%num else 7135%num)else(if lo then 7159%num else 7187%num).
Definition r8b(hi lo:bool):VarOrder.T:=if hi then(if lo then 7110%num else 7134%num)else(if lo then 7158%num else 7186%num).
Definition v(hi lo:bool):VarOrder.T:=if hi then(if lo then 7106%num else 7130%num)else(if lo then 7154%num else 7181%num).
Definition r1(hi lo:bool):VarOrder.T:=if hi then(if lo then 7105%num else 7129%num)else(if lo then 7153%num else 7180%num).
Definition mid(hi lo:bool):VarOrder.T:=if hi then(if lo then 7091%num else 7115%num)else(if lo then 7139%num else 7163%num).
Definition mr(hi lo:bool):VarOrder.T:=if hi then(if lo then 7104%num else 7128%num)else(if lo then 7152%num else 7179%num).
Definition last(hi lo:bool):VarOrder.T:=if hi then(if lo then 7085%num else 7084%num)else(if lo then 7089%num else 7088%num).
Definition lr(hi lo:bool):VarOrder.T:=if hi then(if lo then 7090%num else 7114%num)else(if lo then 7138%num else 7162%num).
Definition pos_r121(hi lo:bool):nat:=if hi then(if lo then 95360 else 95308)else(if lo then 95256 else 95200).
Definition body_r121(hi lo:bool):fexpr VarOrder.T:=(@Eref VarOrder.T(inputid hi lo)).
Lemma P_r121 hi lo:List.In(@Snode VarOrder.T(r121 hi lo)(body_r121 hi lo))lo_module_0_stmts.
Proof.
 have B:all(fun j=>j<size lo_module_0_stmts)[::pos_r121 hi lo]. { destruct hi,lo; vm_compute; reflexivity. }
 have Selected:map(nth (@Sskip VarOrder.T)lo_module_0_stmts)[::pos_r121 hi lo]=[::@Snode VarOrder.T(r121 hi lo)(body_r121 hi lo)].
 { destruct hi,lo; vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::pos_r121 hi lo]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|rewrite Selected; by left]. Qed.
Definition pos_flag(hi lo:bool):nat:=if hi then(if lo then 95363 else 95311)else(if lo then 95259 else 95203).
Definition body_flag(hi lo:bool):fexpr VarOrder.T:=(@Eprim_unop VarOrder.T(Uextr 59 52)(@Eref VarOrder.T(r121 hi lo))).
Lemma P_flag hi lo:List.In(@Snode VarOrder.T(flag hi lo)(body_flag hi lo))lo_module_0_stmts.
Proof.
 have B:all(fun j=>j<size lo_module_0_stmts)[::pos_flag hi lo]. { destruct hi,lo; vm_compute; reflexivity. }
 have Selected:map(nth (@Sskip VarOrder.T)lo_module_0_stmts)[::pos_flag hi lo]=[::@Snode VarOrder.T(flag hi lo)(body_flag hi lo)].
 { destruct hi,lo; vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::pos_flag hi lo]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|rewrite Selected; by left]. Qed.
Definition pos_r8a(hi lo:bool):nat:=if hi then(if lo then 95367 else 95315)else(if lo then 95263 else 95207).
Definition body_r8a(hi lo:bool):fexpr VarOrder.T:=(@Eref VarOrder.T(flag hi lo)).
Lemma P_r8a hi lo:List.In(@Snode VarOrder.T(r8a hi lo)(body_r8a hi lo))lo_module_0_stmts.
Proof.
 have B:all(fun j=>j<size lo_module_0_stmts)[::pos_r8a hi lo]. { destruct hi,lo; vm_compute; reflexivity. }
 have Selected:map(nth (@Sskip VarOrder.T)lo_module_0_stmts)[::pos_r8a hi lo]=[::@Snode VarOrder.T(r8a hi lo)(body_r8a hi lo)].
 { destruct hi,lo; vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::pos_r8a hi lo]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|rewrite Selected; by left]. Qed.
Definition pos_r8b(hi lo:bool):nat:=if hi then(if lo then 95368 else 95316)else(if lo then 95264 else 95208).
Definition body_r8b(hi lo:bool):fexpr VarOrder.T:=(@Eref VarOrder.T(r8a hi lo)).
Lemma P_r8b hi lo:List.In(@Snode VarOrder.T(r8b hi lo)(body_r8b hi lo))lo_module_0_stmts.
Proof.
 have B:all(fun j=>j<size lo_module_0_stmts)[::pos_r8b hi lo]. { destruct hi,lo; vm_compute; reflexivity. }
 have Selected:map(nth (@Sskip VarOrder.T)lo_module_0_stmts)[::pos_r8b hi lo]=[::@Snode VarOrder.T(r8b hi lo)(body_r8b hi lo)].
 { destruct hi,lo; vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::pos_r8b hi lo]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|rewrite Selected; by left]. Qed.
Definition pos_v(hi lo:bool):nat:=if hi then(if lo then 95369 else 95317)else(if lo then 95265 else 95209).
Definition body_v(hi lo:bool):fexpr VarOrder.T:=(@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T(r8b hi lo))).
Lemma P_v hi lo:List.In(@Snode VarOrder.T(v hi lo)(body_v hi lo))lo_module_0_stmts.
Proof.
 have B:all(fun j=>j<size lo_module_0_stmts)[::pos_v hi lo]. { destruct hi,lo; vm_compute; reflexivity. }
 have Selected:map(nth (@Sskip VarOrder.T)lo_module_0_stmts)[::pos_v hi lo]=[::@Snode VarOrder.T(v hi lo)(body_v hi lo)].
 { destruct hi,lo; vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::pos_v hi lo]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|rewrite Selected; by left]. Qed.
Definition pos_r1(hi lo:bool):nat:=if hi then(if lo then 95386 else 95334)else(if lo then 95282 else 95227).
Definition body_r1(hi lo:bool):fexpr VarOrder.T:=(@Eref VarOrder.T(v hi lo)).
Lemma P_r1 hi lo:List.In(@Snode VarOrder.T(r1 hi lo)(body_r1 hi lo))lo_module_0_stmts.
Proof.
 have B:all(fun j=>j<size lo_module_0_stmts)[::pos_r1 hi lo]. { destruct hi,lo; vm_compute; reflexivity. }
 have Selected:map(nth (@Sskip VarOrder.T)lo_module_0_stmts)[::pos_r1 hi lo]=[::@Snode VarOrder.T(r1 hi lo)(body_r1 hi lo)].
 { destruct hi,lo; vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::pos_r1 hi lo]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|rewrite Selected; by left]. Qed.
Definition pos_mid(hi lo:bool):nat:=if hi then(if lo then 95387 else 95335)else(if lo then 95283 else 95228).
Definition body_mid(hi lo:bool):fexpr VarOrder.T:=(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T(r1 hi lo))(@Eref VarOrder.T(mr hi lo))).
Lemma P_mid hi lo:List.In(@Snode VarOrder.T(mid hi lo)(body_mid hi lo))lo_module_0_stmts.
Proof.
 have B:all(fun j=>j<size lo_module_0_stmts)[::pos_mid hi lo]. { destruct hi,lo; vm_compute; reflexivity. }
 have Selected:map(nth (@Sskip VarOrder.T)lo_module_0_stmts)[::pos_mid hi lo]=[::@Snode VarOrder.T(mid hi lo)(body_mid hi lo)].
 { destruct hi,lo; vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::pos_mid hi lo]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|rewrite Selected; by left]. Qed.
Definition pos_last(hi lo:bool):nat:=if hi then(if lo then 95411 else 95359)else(if lo then 95307 else 95255).
Definition body_last(hi lo:bool):fexpr VarOrder.T:=(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T(mid hi lo))(@Eref VarOrder.T(lr hi lo))).
Lemma P_last hi lo:List.In(@Snode VarOrder.T(last hi lo)(body_last hi lo))lo_module_0_stmts.
Proof.
 have B:all(fun j=>j<size lo_module_0_stmts)[::pos_last hi lo]. { destruct hi,lo; vm_compute; reflexivity. }
 have Selected:map(nth (@Sskip VarOrder.T)lo_module_0_stmts)[::pos_last hi lo]=[::@Snode VarOrder.T(last hi lo)(body_last hi lo)].
 { destruct hi,lo; vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::pos_last hi lo]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|rewrite Selected; by left]. Qed.
Lemma Q_r121 hi lo:ITLBTypeQuery.ITLBTypeQuery.checked(r121 hi lo)(Fuint 121)=true.
Proof. destruct hi,lo; vm_compute; reflexivity. Qed.
Lemma Q_flag hi lo:ITLBTypeQuery.ITLBTypeQuery.checked(flag hi lo)(Fuint 8)=true.
Proof. destruct hi,lo; vm_compute; reflexivity. Qed.
Lemma Q_r8a hi lo:ITLBTypeQuery.ITLBTypeQuery.checked(r8a hi lo)(Fuint 8)=true.
Proof. destruct hi,lo; vm_compute; reflexivity. Qed.
Lemma Q_r8b hi lo:ITLBTypeQuery.ITLBTypeQuery.checked(r8b hi lo)(Fuint 8)=true.
Proof. destruct hi,lo; vm_compute; reflexivity. Qed.
Lemma Q_v hi lo:ITLBTypeQuery.ITLBTypeQuery.checked(v hi lo)(Fuint 1)=true.
Proof. destruct hi,lo; vm_compute; reflexivity. Qed.
Lemma Q_r1 hi lo:ITLBTypeQuery.ITLBTypeQuery.checked(r1 hi lo)(Fuint 1)=true.
Proof. destruct hi,lo; vm_compute; reflexivity. Qed.
Lemma Q_mid hi lo:ITLBTypeQuery.ITLBTypeQuery.checked(mid hi lo)(Fuint 1)=true.
Proof. destruct hi,lo; vm_compute; reflexivity. Qed.
Lemma Q_mr hi lo:ITLBTypeQuery.ITLBTypeQuery.checked(mr hi lo)(Fuint 1)=true.
Proof. destruct hi,lo; vm_compute; reflexivity. Qed.
Lemma Q_lr hi lo:ITLBTypeQuery.ITLBTypeQuery.checked(lr hi lo)(Fuint 1)=true.
Proof. destruct hi,lo; vm_compute; reflexivity. Qed.
Lemma input_wire hi lo:check_wire S.table S.base(inputid hi lo)121.
Proof. destruct hi,lo;vm_compute;reflexivity. Qed.
Lemma value_unary op e store te:C.value(@Eprim_unop VarOrder.T op e)store te=LoFirrtl.eunop_op op(LoFirrtl.type_of_fexpr e te)(C.value e store te).
Proof. unfold C.value. simpl. destruct(expression_without_memory_preserves_register_store e Store.empty store te)as[word Value]. rewrite Value. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem valid hi lo {choices phase previous sample states}(view:edge_view choices phase previous sample states):
 is_zero(Store.acc(last hi lo)(lane_store view))=false ->nth false(Store.acc(inputid hi lo)(lane_store view))52=true.
Proof.
 move=> Live. have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have T_input:=wire Snap _ 121(input_wire hi lo).
 have T_r121:=ITLBTypeQuery.ITLBTypeQuery.typed Snap _ (Fuint 121)(Q_r121 hi lo).
 have T_flag:=ITLBTypeQuery.ITLBTypeQuery.typed Snap _ (Fuint 8)(Q_flag hi lo).
 have T_r8a:=ITLBTypeQuery.ITLBTypeQuery.typed Snap _ (Fuint 8)(Q_r8a hi lo).
 have T_r8b:=ITLBTypeQuery.ITLBTypeQuery.typed Snap _ (Fuint 8)(Q_r8b hi lo).
 have T_v:=ITLBTypeQuery.ITLBTypeQuery.typed Snap _ (Fuint 1)(Q_v hi lo).
 have T_r1:=ITLBTypeQuery.ITLBTypeQuery.typed Snap _ (Fuint 1)(Q_r1 hi lo).
 have T_mid:=ITLBTypeQuery.ITLBTypeQuery.typed Snap _ (Fuint 1)(Q_mid hi lo).
 have T_mr:=ITLBTypeQuery.ITLBTypeQuery.typed Snap _ (Fuint 1)(Q_mr hi lo).
 have T_lr:=ITLBTypeQuery.ITLBTypeQuery.typed Snap _ (Fuint 1)(Q_lr hi lo).
 have[MidLive _]:=NonzeroBand.NonzeroBand.operands choices phase[::](view_types view)(lane_store view)
 (last hi lo)(mid hi lo)(lr hi lo)1 1 T_mid T_lr (view_nodes view _ _ (snode_is_pending _ _ _ (P_last hi lo)))Live.
 have[RefLive _]:=NonzeroBand.NonzeroBand.operands choices phase[::](view_types view)(lane_store view)
 (mid hi lo)(r1 hi lo)(mr hi lo)1 1 T_r1 T_mr (view_nodes view _ _ (snode_is_pending _ _ _ (P_mid hi lo)))MidLive.
 have[_ W_r121]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
 (view_types view)(lane_store view)(r121 hi lo)_ (view_nodes view _ _ (snode_is_pending _ _ _ (P_r121 hi lo)))Logic.eq_refl.
 cbn[body_r121 LoFirrtl.type_of_fexpr]in W_r121.
 rewrite T_input ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in W_r121.
 have[_ W_flag]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
 (view_types view)(lane_store view)(flag hi lo)_ (view_nodes view _ _ (snode_is_pending _ _ _ (P_flag hi lo)))Logic.eq_refl.
 cbn[body_flag LoFirrtl.type_of_fexpr]in W_flag.
 rewrite value_unary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in W_flag.
 cbn[LoFirrtl.eunop_op]in W_flag.
 have[_ W_r8a]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
 (view_types view)(lane_store view)(r8a hi lo)_ (view_nodes view _ _ (snode_is_pending _ _ _ (P_r8a hi lo)))Logic.eq_refl.
 cbn[body_r8a LoFirrtl.type_of_fexpr]in W_r8a.
 rewrite T_flag ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in W_r8a.
 have[_ W_r8b]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
 (view_types view)(lane_store view)(r8b hi lo)_ (view_nodes view _ _ (snode_is_pending _ _ _ (P_r8b hi lo)))Logic.eq_refl.
 cbn[body_r8b LoFirrtl.type_of_fexpr]in W_r8b.
 rewrite T_r8a ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in W_r8b.
 have[_ W_v]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
 (view_types view)(lane_store view)(v hi lo)_ (view_nodes view _ _ (snode_is_pending _ _ _ (P_v hi lo)))Logic.eq_refl.
 cbn[body_v LoFirrtl.type_of_fexpr]in W_v.
 rewrite value_unary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in W_v.
 cbn[LoFirrtl.eunop_op]in W_v.
 have[_ W_r1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
 (view_types view)(lane_store view)(r1 hi lo)_ (view_nodes view _ _ (snode_is_pending _ _ _ (P_r1 hi lo)))Logic.eq_refl.
 cbn[body_r1 LoFirrtl.type_of_fexpr]in W_r1.
 rewrite T_v ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in W_r1.
 rewrite W_r1 W_v W_r8b W_r8a W_flag W_r121 in RefLive.
 exact(TLBValidBitMath.TLBValidBitMath.valid _ RefLive).
Qed.
Print Assumptions valid.
End ITLBHitLaneValid.
