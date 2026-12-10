From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane CSROperand2AddressBindings NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ParameterizedRFTransitionCone.
Module CSROperand2Address.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma wire_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In (id,Fuint 64) CSROperand2AddressBindings.CSROperand2AddressBindings.wires ->
 TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check:=CSROperand2AddressBindings.CSROperand2AddressBindings.canonical_wires.
 unfold CSROperand2AddressBindings.CSROperand2AddressBindings.checked_wires in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id (Fuint 64) Found).
Qed.
Lemma extract_low0 hi word : extract hi 0 word=low (hi+1) word.
Proof.
 unfold extract. rewrite subn0. rewrite -{1}(size_low (hi+1) word). exact (high_size _).
Qed.
Theorem actual_address {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (43683%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 low 12 (Store.acc (7572%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 pose te:=ActualFlatEdgeView.ActualFlatEdgeView.view_types view.
 pose store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have E0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (7955%num) (7572%num) 64
 ltac:(apply CSROperand2AddressBindings.CSROperand2AddressBindings.pending;unfold CSROperand2AddressBindings.CSROperand2AddressBindings.statements;left;reflexivity)
 (wire_type view (7955%num) ltac:(unfold CSROperand2AddressBindings.CSROperand2AddressBindings.wires;left;reflexivity)).
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41413%num) _
 ltac:(apply CSROperand2AddressBindings.CSROperand2AddressBindings.pending;unfold CSROperand2AddressBindings.CSROperand2AddressBindings.statements;do 1 right;left;reflexivity).
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (41413%num) _ N1 Logic.eq_refl.
 change (Store.acc (41413%num) store=LoCircuit.LoCircuit.fit (Fuint 64) (extract 63 0 (Store.acc (7955%num) store))) in E1.
 rewrite extract_low0 -ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in E1.
 have E2:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (41540%num) (41413%num) 64
 ltac:(apply CSROperand2AddressBindings.CSROperand2AddressBindings.pending;unfold CSROperand2AddressBindings.CSROperand2AddressBindings.statements;do 2 right;left;reflexivity)
 (wire_type view (41540%num) ltac:(unfold CSROperand2AddressBindings.CSROperand2AddressBindings.wires;do 1 right;left;reflexivity)).
 have N3:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43683%num) _
 ltac:(apply CSROperand2AddressBindings.CSROperand2AddressBindings.pending;unfold CSROperand2AddressBindings.CSROperand2AddressBindings.statements;do 3 right;left;reflexivity).
 have [_ E3]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43683%num) _ N3 Logic.eq_refl.
 change (Store.acc (43683%num) store=LoCircuit.LoCircuit.fit (Fuint 12) (extract 11 0 (Store.acc (41540%num) store))) in E3.
 rewrite E3 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 12 (extract 11 0 (Store.acc (41540%num) store)) (size_extract 11 0 (Store.acc (41540%num) store))) extract_low0 E2 E1 E0
 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !low_low;reflexivity.
Qed.
Print Assumptions actual_address.
End CSROperand2Address.
