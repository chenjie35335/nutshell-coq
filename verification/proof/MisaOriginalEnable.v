From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MisaOriginalEnableBindings NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ParameterizedRFTransitionCone MscratchWriteOwnerZero LoExpressionFacts.
Module MisaOriginalEnable.





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Ltac member := apply NutProof.MisaOriginalEnableBindings.MisaOriginalEnableBindings.pending;unfold NutProof.MisaOriginalEnableBindings.MisaOriginalEnableBindings.statements;cbn [List.In];tauto.
Lemma wire_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In (id,Fuint 1) NutProof.MisaOriginalEnableBindings.MisaOriginalEnableBindings.wires -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=> Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check:=NutProof.MisaOriginalEnableBindings.MisaOriginalEnableBindings.canonical_wires. unfold NutProof.MisaOriginalEnableBindings.MisaOriginalEnableBindings.checked_wires in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id (Fuint 1) Found).
Qed.
Lemma one_nonzero word : size word= 1 -> is_zero word=false -> word=[::true].
Proof.
 move=> Width Valid. destruct word as [|bit [|other rest]]; cbn [size] in Width; try discriminate.
 destruct bit; first reflexivity. discriminate Valid.
Qed.
(* Checker valid is a registered value. Current reset-off is deliberately
   explicit; it does not follow merely from the occupied checker token. *)
Theorem actual_enable {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (9772%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 is_zero (Store.acc (1297%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true ->
 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr lo_assert_44_enable (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 firrtl.LoCircuit.LoCircuit.value lo_assert_44_enable (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=[::true].
Proof.
 move=> Valid Reset.
 pose te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have T8603:=wire_type view (8603%num) ltac:(unfold NutProof.MisaOriginalEnableBindings.MisaOriginalEnableBindings.wires;do 0 right;left;reflexivity).
 have T8900:=wire_type view (8900%num) ltac:(unfold NutProof.MisaOriginalEnableBindings.MisaOriginalEnableBindings.wires;do 1 right;left;reflexivity).
 have T9772:=wire_type view (9772%num) ltac:(unfold NutProof.MisaOriginalEnableBindings.MisaOriginalEnableBindings.wires;do 2 right;left;reflexivity).
 have T8604:=wire_type view (8604%num) ltac:(unfold NutProof.MisaOriginalEnableBindings.MisaOriginalEnableBindings.wires;do 3 right;left;reflexivity).
 have T7922:=wire_type view (7922%num) ltac:(unfold NutProof.MisaOriginalEnableBindings.MisaOriginalEnableBindings.wires;do 4 right;left;reflexivity).
 have E8603:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8603%num) (8388%num) 1 ltac:(member) T8603.
 have E8900:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8900%num) (8603%num) 1 ltac:(member) T8900.
 have E9772:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (9772%num) (8900%num) 1 ltac:(member) T9772.
 have W8603:size (Store.acc (8603%num) store)= 1 by rewrite E8603 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 rewrite E8900 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ W8603) in E9772.
 have V8603:is_zero (Store.acc (8603%num) store)=false by rewrite -E9772.
 have Word8603:=one_nonzero _ W8603 V8603.
 have E8604:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8604%num) (7922%num) 1 ltac:(member) T8604.
 have E7922:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (7922%num) (1297%num) 1 ltac:(member) T7922.
 have W8604:size (Store.acc (8604%num) store)= 1 by rewrite E8604 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Z8604:is_zero (Store.acc (8604%num) store)=true.
 { rewrite E8604 E7922. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
   apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. exact Reset. }
 have Word8604:Store.acc (8604%num) store=[::false].
 { by rewrite (is_zero_zeros Z8604) W8604. }
 have N9016:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9016%num) _ ltac:(member).
 have [T9016 E9016]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (9016%num) _ N9016 Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T9016,E9016. rewrite T8604 in T9016,E9016.
 change (TE.vtyp (9016%num) te=Fuint 1) in T9016.
 change (Store.acc (9016%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (8604%num) store)) in E9016.
 rewrite Word8604 in E9016. change (Store.acc (9016%num) store=[::false]) in E9016.
 have N8705:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8705%num) _ ltac:(member).
 have [T8705 E8705]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (8705%num) _ N8705 Logic.eq_refl.
 change (TE.vtyp (8705%num) te=Fuint 1) in T8705.
 rewrite LoExpressionFacts.value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E8705.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E8705. rewrite T9016 E9016 in E8705.
 change (Store.acc (8705%num) store=[::true]) in E8705.
 split.
 - unfold lo_assert_44_enable. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]. by rewrite T8603 T8705.
 - unfold lo_assert_44_enable. rewrite !LoExpressionFacts.value_binary.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]. rewrite T8603 T8705 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Word8603 E8705.
   reflexivity.
Qed.
Print Assumptions actual_enable.
End MisaOriginalEnable.
