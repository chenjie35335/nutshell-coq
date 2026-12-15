From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoRootInstances LoExpressionFacts.
From NutProof Require MemoryWidthInitialInactiveValues MemoryWidthEnableBindings UIntForwardingFacts.
From NutTLBAddresses Require AddressBindings.
Module AddressObservation.
Local Opaque lo_module_0_stmts.
Lemma head_zero bs:is_zero bs=true -> head false bs=false.
Proof. destruct bs as[|[|] rest];try reflexivity. rewrite is_zero_cons. discriminate. Qed.
Lemma read0_false_not_enabled choices phase state:
 is_zero(Store.acc 8786%num(LoCircuit.LoCircuit.current_values state))=true ->
 ~LoFormalVerification.LoFormalVerification.expr_true choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable 83)lo_module_0_ports lo_module_0_stmts lo_assert_83_enable state.
Proof.
 move=> Zero Enabled.
 have VT:=AddressBindings.AddressBindings.canonical_wire 8786%num ltac:(cbn[AddressBindings.AddressBindings.wires List.In];tauto).
 have RT:=AddressBindings.AddressBindings.canonical_node 8785%num ltac:(cbn[AddressBindings.AddressBindings.nodes List.In];tauto).
 unfold LoFormalVerification.LoFormalVerification.expr_true in Enabled. fold OX_T.canonical_types in Enabled.
 destruct Enabled as[_ Value].
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value lo_assert_83_enable choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable 83)(LoCircuit.LoCircuit.current_values state)OX_T.canonical_types Logic.eq_refl)in Value.
 unfold lo_assert_83_enable in Value. rewrite !value_binary in Value.
 cbv beta iota zeta delta[LoFirrtl.type_of_fexpr]in Value. rewrite VT RT in Value.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value.
 change (Some (andB (andB (andB [::true] (Store.acc 8786%num (LoCircuit.LoCircuit.current_values state))) (Store.acc 8785%num (LoCircuit.LoCircuit.current_values state))) [::true]) = Some [::true]) in Value.
 injection Value as Equal. have Head:=f_equal(@head bool false)Equal.
 rewrite !UIntForwardingFacts.UIntForwardingFacts.head_andB in Head. rewrite (head_zero _ Zero) in Head. discriminate Head.
Qed.
Lemma read1_false_not_enabled choices phase state:
 is_zero(Store.acc 8789%num(LoCircuit.LoCircuit.current_values state))=true ->
 ~LoFormalVerification.LoFormalVerification.expr_true choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable 84)lo_module_0_ports lo_module_0_stmts lo_assert_84_enable state.
Proof.
 move=> Zero Enabled.
 have VT:=AddressBindings.AddressBindings.canonical_wire 8789%num ltac:(cbn[AddressBindings.AddressBindings.wires List.In];tauto).
 have RT:=AddressBindings.AddressBindings.canonical_node 8788%num ltac:(cbn[AddressBindings.AddressBindings.nodes List.In];tauto).
 unfold LoFormalVerification.LoFormalVerification.expr_true in Enabled. fold OX_T.canonical_types in Enabled.
 destruct Enabled as[_ Value].
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value lo_assert_84_enable choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable 84)(LoCircuit.LoCircuit.current_values state)OX_T.canonical_types Logic.eq_refl)in Value.
 unfold lo_assert_84_enable in Value. rewrite !value_binary in Value.
 cbv beta iota zeta delta[LoFirrtl.type_of_fexpr]in Value. rewrite VT RT in Value.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value.
 change (Some (andB (andB (andB [::true] (Store.acc 8789%num (LoCircuit.LoCircuit.current_values state))) (Store.acc 8788%num (LoCircuit.LoCircuit.current_values state))) [::true]) = Some [::true]) in Value.
 injection Value as Equal. have Head:=f_equal(@head bool false)Equal.
 rewrite !UIntForwardingFacts.UIntForwardingFacts.head_andB in Head. rewrite (head_zero _ Zero) in Head. discriminate Head.
Qed.
Lemma read2_false_not_enabled choices phase state:
 is_zero(Store.acc 8792%num(LoCircuit.LoCircuit.current_values state))=true ->
 ~LoFormalVerification.LoFormalVerification.expr_true choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable 85)lo_module_0_ports lo_module_0_stmts lo_assert_85_enable state.
Proof.
 move=> Zero Enabled.
 have VT:=AddressBindings.AddressBindings.canonical_wire 8792%num ltac:(cbn[AddressBindings.AddressBindings.wires List.In];tauto).
 have RT:=AddressBindings.AddressBindings.canonical_node 8791%num ltac:(cbn[AddressBindings.AddressBindings.nodes List.In];tauto).
 unfold LoFormalVerification.LoFormalVerification.expr_true in Enabled. fold OX_T.canonical_types in Enabled.
 destruct Enabled as[_ Value].
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value lo_assert_85_enable choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable 85)(LoCircuit.LoCircuit.current_values state)OX_T.canonical_types Logic.eq_refl)in Value.
 unfold lo_assert_85_enable in Value. rewrite !value_binary in Value.
 cbv beta iota zeta delta[LoFirrtl.type_of_fexpr]in Value. rewrite VT RT in Value.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value.
 change (Some (andB (andB (andB [::true] (Store.acc 8792%num (LoCircuit.LoCircuit.current_values state))) (Store.acc 8791%num (LoCircuit.LoCircuit.current_values state))) [::true]) = Some [::true]) in Value.
 injection Value as Equal. have Head:=f_equal(@head bool false)Equal.
 rewrite !UIntForwardingFacts.UIntForwardingFacts.head_andB in Head. rewrite (head_zero _ Zero) in Head. discriminate Head.
Qed.
Definition originals choices phase states:=
 lo_assert_backend_wbu_checker_assert_14_83 choices phase states /\
 lo_assert_backend_wbu_checker_assert_13_84 choices phase states /\
 lo_assert_backend_wbu_checker_assert_12_85 choices phase states.
Lemma cleared choices phase states actual: LoCircuit.LoCircuit.state_at[::]states=Some actual ->
 is_zero(Store.acc 8786%num(LoCircuit.LoCircuit.current_values actual))=true ->
 is_zero(Store.acc 8789%num(LoCircuit.LoCircuit.current_values actual))=true ->
 is_zero(Store.acc 8792%num(LoCircuit.LoCircuit.current_values actual))=true ->
 originals choices phase states.
Proof.
 move=>Root A B C. unfold originals. split;[|split].
 - unfold lo_assert_backend_wbu_checker_assert_14_83.
   apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts 83 choices phase lo_assert_83_enable lo_assert_83_predicate states x0_top_lookup x0_instance_free)).
   rewrite Root. move=> Enabled. exfalso. exact(read0_false_not_enabled choices phase actual A Enabled).
 - unfold lo_assert_backend_wbu_checker_assert_13_84.
   apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts 84 choices phase lo_assert_84_enable lo_assert_84_predicate states x0_top_lookup x0_instance_free)).
   rewrite Root. move=> Enabled. exfalso. exact(read1_false_not_enabled choices phase actual B Enabled).
 - unfold lo_assert_backend_wbu_checker_assert_12_85.
   apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts 85 choices phase lo_assert_85_enable lo_assert_85_predicate states x0_top_lookup x0_instance_free)).
   rewrite Root. move=> Enabled. exfalso. exact(read2_false_not_enabled choices phase actual C Enabled).
Qed.
End AddressObservation.
