From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane ReferenceSretPermissionBindings NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ParameterizedRFTransitionCone LoExpressionFacts MstatusBitProjection.
Module ReferenceSretPermission.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id typ :
 List.In (id,typ) ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.fields -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check:=ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.canonical_fields. unfold ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.checked_fields in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Lemma extract_one index word : extract index index word=[::nth false word index].
Proof.
 have Size:size (extract index index word)= 1 by rewrite size_extract subnn.
 have Bit:nth false (extract index index word) 0=nth false word index.
 { have Pad:1-(index+1)=0 by rewrite addn1 subSS sub0n.
   have Offset:index+1-1=index by rewrite addnK.
   rewrite /extract /high size_low subnn Pad Offset zeros0 cat0s nth_drop addn0.
   apply MstatusBitProjection.MstatusBitProjection.nth_low_inside. by rewrite addn1. }
 destruct (extract index index word) as [|b [|c tail]];cbn [size] in Size;try discriminate.
 change (b=nth false word index) in Bit. by rewrite Bit.
Qed.
Theorem actual_illegal_sret_gate {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (21080%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::is_zero (Store.acc (14667%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) || ((Store.acc (14667%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))==from_N 2 1) && nth false (Store.acc (14665%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) 22)].
Proof.
 pose te:=ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have T9626:=field_type view (9626%num) (Fuint 2) ltac:(unfold ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.fields;left;reflexivity).
 have T9688:=field_type view (9688%num) (Fuint 64) ltac:(unfold ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.fields;right;left;reflexivity).
 have Node14667:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14667%num) _ ltac:(apply ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.pending;unfold ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.statements;do 0 right;left;reflexivity).
 have [T14667 E14667]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (14667%num) _ Node14667 Logic.eq_refl.
 change (TE.vtyp (14667%num) te=TE.vtyp (9626%num) te) in T14667. rewrite T9626 in T14667.
 change (Store.acc (14667%num) store=LoCircuit.LoCircuit.fit (TE.vtyp (9626%num) te) (Store.acc (9626%num) store)) in E14667. rewrite T9626 in E14667.
 have Node14665:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14665%num) _ ltac:(apply ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.pending;unfold ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.statements;do 1 right;left;reflexivity).
 have [T14665 E14665]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (14665%num) _ Node14665 Logic.eq_refl.
 change (TE.vtyp (14665%num) te=TE.vtyp (9688%num) te) in T14665. rewrite T9688 in T14665.
 change (Store.acc (14665%num) store=LoCircuit.LoCircuit.fit (TE.vtyp (9688%num) te) (Store.acc (9688%num) store)) in E14665. rewrite T9688 in E14665.
 have Node35066:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (35066%num) _ ltac:(apply ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.pending;unfold ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.statements;do 2 right;left;reflexivity).
 have [T35066 E35066]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35066%num) _ Node35066 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35066. cbn [LoFirrtl.type_of_fexpr] in T35066,E35066.
 rewrite T14667 in T35066,E35066.
 change (TE.vtyp (35066%num) te=Fuint 1) in T35066.
 have Node35068:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (35068%num) _ ltac:(apply ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.pending;unfold ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.statements;do 3 right;left;reflexivity).
 have [T35068 E35068]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35068%num) _ Node35068 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35068. cbn [LoFirrtl.type_of_fexpr] in T35068,E35068.
 rewrite T14667 in T35068,E35068.
 change (TE.vtyp (35068%num) te=Fuint 1) in T35068.
 have Node22381:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (22381%num) _ ltac:(apply ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.pending;unfold ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.statements;do 4 right;left;reflexivity).
 have [T22381 E22381]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (22381%num) _ Node22381 Logic.eq_refl.
 change (TE.vtyp (22381%num) te=TE.vtyp (14665%num) te) in T22381. rewrite T14665 in T22381.
 change (Store.acc (22381%num) store=LoCircuit.LoCircuit.fit (TE.vtyp (14665%num) te) (Store.acc (14665%num) store)) in E22381. rewrite T14665 in E22381.
 have Node35071:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (35071%num) _ ltac:(apply ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.pending;unfold ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.statements;do 5 right;left;reflexivity).
 have [T35071 E35071]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35071%num) _ Node35071 Logic.eq_refl.
 change (TE.vtyp (35071%num) te=Fuint 1) in T35071.
 change (Store.acc (35071%num) store=LoCircuit.LoCircuit.fit (Fuint 1) (extract 22 22 (Store.acc (22381%num) store))) in E35071.
 have Node35070:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (35070%num) _ ltac:(apply ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.pending;unfold ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.statements;do 6 right;left;reflexivity).
 have [T35070 E35070]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35070%num) _ Node35070 Logic.eq_refl.
 change (TE.vtyp (35070%num) te=TE.vtyp (35071%num) te) in T35070. rewrite T35071 in T35070.
 change (Store.acc (35070%num) store=LoCircuit.LoCircuit.fit (TE.vtyp (35071%num) te) (Store.acc (35071%num) store)) in E35070. rewrite T35071 in E35070.
 have Node35069:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (35069%num) _ ltac:(apply ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.pending;unfold ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.statements;do 7 right;left;reflexivity).
 have [T35069 E35069]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35069%num) _ Node35069 Logic.eq_refl.
 change (TE.vtyp (35069%num) te=TE.vtyp (35070%num) te) in T35069. rewrite T35070 in T35069.
 change (Store.acc (35069%num) store=LoCircuit.LoCircuit.fit (TE.vtyp (35070%num) te) (Store.acc (35070%num) store)) in E35069. rewrite T35070 in E35069.
 have Node35067:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (35067%num) _ ltac:(apply ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.pending;unfold ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.statements;do 8 right;left;reflexivity).
 have [T35067 E35067]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35067%num) _ Node35067 Logic.eq_refl.
 change (TE.vtyp (35067%num) te=Fuint 1) in T35067.
 change (Store.acc (35067%num) store=LoCircuit.LoCircuit.fit (Fuint 1) (extract 0 0 (Store.acc (35069%num) store))) in E35067.
 have Node35065:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (35065%num) _ ltac:(apply ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.pending;unfold ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.statements;do 9 right;left;reflexivity).
 have [T35065 E35065]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35065%num) _ Node35065 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35065. cbn [LoFirrtl.type_of_fexpr] in T35065,E35065.
 rewrite T35068 T35067 in T35065,E35065.
 change (TE.vtyp (35065%num) te=Fuint 1) in T35065.
 have Node21080:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21080%num) _ ltac:(apply ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.pending;unfold ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.statements;do 10 right;left;reflexivity).
 have [T21080 E21080]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (21080%num) _ Node21080 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E21080. cbn [LoFirrtl.type_of_fexpr] in T21080,E21080.
 rewrite T35066 T35065 in T21080,E21080.
 change (TE.vtyp (21080%num) te=Fuint 1) in T21080.
 have Bit:Store.acc (35067%num) store=[::nth false (Store.acc (14665%num) store) 22].
 { rewrite E35067 E35069 E35070 E35071 E22381 !extract_one.
   change ([::nth false (LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (14665%num) store)) 22]=[::nth false (Store.acc (14665%num) store) 22]).
   by rewrite (MstatusBitProjection.MstatusBitProjection.nth_fit_inside 64 _ 22 Logic.eq_refl). }
 have Width:size (Store.acc (14667%num) store)= 2 by rewrite E14667 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change (Store.acc (21080%num) store=[::is_zero (Store.acc (14667%num) store) || ((Store.acc (14667%num) store==from_N 2 1) && nth false (Store.acc (14665%num) store) 22)]).
 rewrite E21080 E35065 E35066 E35068 Bit.
 destruct (Store.acc (14667%num) store) as [|a [|b [|c rest]]];cbn [size] in Width;try discriminate.
 destruct a,b;case:(nth false (Store.acc (14665%num) store) 22);reflexivity.
Qed.
Print Assumptions extract_one.
Print Assumptions actual_illegal_sret_gate.
End ReferenceSretPermission.
