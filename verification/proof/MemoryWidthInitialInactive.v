From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require MemoryWidthInitialInactiveValues MemoryWidthEnableBindings UIntForwardingFacts.
Module MemoryWidthInitialInactive.
Local Opaque lo_module_0_stmts.
Lemma write_false_not_enabled choices phase state:
 Store.acc 8774%num(LoCircuit.LoCircuit.current_values state)=[::false] ->
 ~LoFormalVerification.LoFormalVerification.expr_true choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable 78)lo_module_0_ports lo_module_0_stmts lo_assert_78_enable state.
Proof.
 move=> Zero Enabled.
 have VT:=MemoryWidthEnableBindings.MemoryWidthEnableBindings.canonical_wire 8774%num ltac:(cbn[MemoryWidthEnableBindings.MemoryWidthEnableBindings.wires List.In];tauto).
 have RT:=MemoryWidthEnableBindings.MemoryWidthEnableBindings.canonical_node 8773%num ltac:(cbn[MemoryWidthEnableBindings.MemoryWidthEnableBindings.nodes List.In];tauto).
 unfold LoFormalVerification.LoFormalVerification.expr_true in Enabled. fold OX_T.canonical_types in Enabled.
 destruct Enabled as[_ Value].
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value lo_assert_78_enable choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable 78)(LoCircuit.LoCircuit.current_values state)OX_T.canonical_types Logic.eq_refl)in Value.
 unfold lo_assert_78_enable in Value. rewrite !value_binary in Value.
 cbv beta iota zeta delta[LoFirrtl.type_of_fexpr]in Value. rewrite VT RT in Value.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Zero in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value.
 change (Some (andB (andB [::false] (Store.acc 8773%num (LoCircuit.LoCircuit.current_values state))) [::true]) = Some [::true]) in Value.
 injection Value as Equal. have Head:=f_equal(@head bool false)Equal.
 rewrite !UIntForwardingFacts.UIntForwardingFacts.head_andB in Head. discriminate Head.
Qed.
Lemma read_false_not_enabled choices phase state:
 Store.acc 8781%num(LoCircuit.LoCircuit.current_values state)=[::false] ->
 ~LoFormalVerification.LoFormalVerification.expr_true choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable 81)lo_module_0_ports lo_module_0_stmts lo_assert_81_enable state.
Proof.
 move=> Zero Enabled.
 have VT:=MemoryWidthEnableBindings.MemoryWidthEnableBindings.canonical_wire 8781%num ltac:(cbn[MemoryWidthEnableBindings.MemoryWidthEnableBindings.wires List.In];tauto).
 have RT:=MemoryWidthEnableBindings.MemoryWidthEnableBindings.canonical_node 8780%num ltac:(cbn[MemoryWidthEnableBindings.MemoryWidthEnableBindings.nodes List.In];tauto).
 unfold LoFormalVerification.LoFormalVerification.expr_true in Enabled. fold OX_T.canonical_types in Enabled.
 destruct Enabled as[_ Value].
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value lo_assert_81_enable choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable 81)(LoCircuit.LoCircuit.current_values state)OX_T.canonical_types Logic.eq_refl)in Value.
 unfold lo_assert_81_enable in Value. rewrite !value_binary in Value.
 cbv beta iota zeta delta[LoFirrtl.type_of_fexpr]in Value. rewrite VT RT in Value.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Zero in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value.
 change (Some (andB (andB [::false] (Store.acc 8780%num (LoCircuit.LoCircuit.current_values state))) [::true]) = Some [::true]) in Value.
 injection Value as Equal. have Head:=f_equal(@head bool false)Equal.
 rewrite !UIntForwardingFacts.UIntForwardingFacts.head_andB in Head. discriminate Head.
Qed.
Theorem initial_width_enables_inactive choices inputs states actual:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 LoCircuit.LoCircuit.state_at[::]states=Some actual ->
 ~LoFormalVerification.LoFormalVerification.expr_true choices LoFormalExpr.LoFormalExpr.Initial[::](LoFormalExpr.LoFormalExpr.PropertyEnable 78)lo_module_0_ports lo_module_0_stmts lo_assert_78_enable actual /\
 ~LoFormalVerification.LoFormalVerification.expr_true choices LoFormalExpr.LoFormalExpr.Initial[::](LoFormalExpr.LoFormalExpr.PropertyEnable 81)lo_module_0_ports lo_module_0_stmts lo_assert_81_enable actual.
Proof.
 move=> Initialize Root.
 have[view _]:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.successful_initial_view choices inputs states Initialize.
 have Same:actual=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view.
 { rewrite(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view)in Root. injection Root. exact(fun Equal=>Logic.eq_sym Equal). }
 subst actual. split.
 - apply(write_false_not_enabled choices LoFormalExpr.LoFormalExpr.Initial). exact(MemoryWidthInitialInactiveValues.MemoryWidthInitialInactiveValues.store_valid_zero view Initialize).
 - apply(read_false_not_enabled choices LoFormalExpr.LoFormalExpr.Initial). exact(MemoryWidthInitialInactiveValues.MemoryWidthInitialInactiveValues.load_valid_zero view Initialize).
Qed.
Print Assumptions initial_width_enables_inactive.
End MemoryWidthInitialInactive.
