From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes MscratchReadWriteAddressBindings MscratchWriteOwnerZero UIntLiteralComparison ParameterizedRFTransitionCone LoExpressionFacts.
Module MscratchReadWriteAddressSignal.





Definition checked_wire := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with
 | Some table=>TE.find (41543%num) table == Some (Fuint 1) | None=>false end.
Lemma canonical_wire : checked_wire=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma wire_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : TE.vtyp (41543%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check:=canonical_wire. unfold checked_wire in Check. rewrite Run in Check. move/eqP:Check=>Found.
 exact (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run (41543%num) (Fuint 1) Found).
Qed.
Theorem write_address {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (43834%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 Store.acc (43683%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 12 832.
Proof.
 move=> Active.
 pose store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 pose te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view.
 have T41543:=wire_type view.
 have N43683:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43683%num) _ ltac:(apply MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.pending;unfold MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.statements;do 0 right;left;reflexivity).
 have [T43683 E43683]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43683%num) _ N43683 Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T43683.
 have N44047:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44047%num) _ ltac:(apply MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.pending;unfold MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.statements;do 1 right;left;reflexivity).
 have [T44047 E44047]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44047%num) _ N44047 Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T44047.
 have N44046:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44046%num) _ ltac:(apply MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.pending;unfold MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.statements;do 2 right;left;reflexivity).
 have [T44046 E44046]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44046%num) _ N44046 Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T44046.
 have N44043:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44043%num) _ ltac:(apply MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.pending;unfold MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.statements;do 3 right;left;reflexivity).
 have [T44043 E44043]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44043%num) _ N44043 Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T44043.
 rewrite T44047 T44046 in T44043.
 have N44045:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44045%num) _ ltac:(apply MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.pending;unfold MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.statements;do 4 right;left;reflexivity).
 have [T44045 E44045]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44045%num) _ N44045 Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T44045.
 have N44042:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44042%num) _ ltac:(apply MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.pending;unfold MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.statements;do 5 right;left;reflexivity).
 have [T44042 E44042]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44042%num) _ N44042 Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T44042.
 rewrite T41543 T44045 in T44042.
 have N44044:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44044%num) _ ltac:(apply MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.pending;unfold MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.statements;do 6 right;left;reflexivity).
 have [T44044 E44044]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44044%num) _ N44044 Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T44044.
 have N44041:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44041%num) _ ltac:(apply MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.pending;unfold MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.statements;do 7 right;left;reflexivity).
 have [T44041 E44041]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44041%num) _ N44041 Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T44041.
 rewrite T44044 T44043 in T44041.
 have N44040:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44040%num) _ ltac:(apply MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.pending;unfold MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.statements;do 8 right;left;reflexivity).
 have [T44040 E44040]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44040%num) _ N44040 Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T44040.
 rewrite T44042 T44041 in T44040.
 have N44039:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44039%num) _ ltac:(apply MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.pending;unfold MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.statements;do 9 right;left;reflexivity).
 have [T44039 E44039]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44039%num) _ N44039 Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T44039.
 have N43314:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43314%num) _ ltac:(apply MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.pending;unfold MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.statements;do 10 right;left;reflexivity).
 have [T43314 E43314]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43314%num) _ N43314 Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T43314.
 rewrite T44040 T44039 in T43314.
 have N44026:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44026%num) _ ltac:(apply MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.pending;unfold MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.statements;do 11 right;left;reflexivity).
 have [T44026 E44026]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44026%num) _ N44026 Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T44026.
 have N43804:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43804%num) _ ltac:(apply MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.pending;unfold MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.statements;do 12 right;left;reflexivity).
 have [T43804 E43804]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43804%num) _ N43804 Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T43804.
 rewrite T43314 T44026 in T43804.
 have N43839:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43839%num) _ ltac:(apply MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.pending;unfold MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.statements;do 13 right;left;reflexivity).
 have [T43839 E43839]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43839%num) _ N43839 Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T43839.
 have N43834:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43834%num) _ ltac:(apply MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.pending;unfold MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.statements;do 14 right;left;reflexivity).
 have [T43834 E43834]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43834%num) _ N43834 Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T43834.
 rewrite T43804 T43839 in T43834.
 have Width:size (Store.acc (43683%num) store)= 12.
 { rewrite E43683 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E43839.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E43839. rewrite T43683 in E43839.
 change (Store.acc (43839%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 12) (Fuint 10) (Store.acc (43683%num) store)
 [::false;false;false;false;false;false;true;false;true;true])) in E43839.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op firrtl.Firrtl_with_implicit_widths.LoFirrtl.binop_bcmp] in E43839.
 rewrite Width /= zext0 in E43839.
 change (Store.acc (43839%num) store=[::Store.acc (43683%num) store==from_nat 12 832]) in E43839.
 case Equal:(Store.acc (43683%num) store==from_nat 12 832); first exact (eqP Equal).
 have GuardZero:is_zero (Store.acc (43839%num) store)=true by rewrite E43839 Equal.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E43834.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E43834. rewrite T43804 T43839 in E43834.
 have SinkZero:is_zero (Store.acc (43834%num) store)=true.
 { rewrite E43834. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_uint_right. exact GuardZero. }
 by rewrite SinkZero in Active.
Qed.
Print Assumptions write_address.
End MscratchReadWriteAddressSignal.
