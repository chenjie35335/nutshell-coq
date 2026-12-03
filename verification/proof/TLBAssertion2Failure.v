From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalVerification.
From NutProof Require Import NutCoreModel LoExpressionFacts TLBReadCone TLBAssertion2Types LoRootInstances.
Module A2C := LoCircuit.LoCircuit.
Module A2F := LoFormalExpr.LoFormalExpr.
Module A2P := LoFormalVerification.LoFormalVerification.
Module A2L := LoFirrtl.
Strategy -100 [tlb2_canonical_types].
Lemma tlb2_failure_root_lookup :
 A2C.find_module (0%num) [::lo_module_0] = Some (@FInmod VarOrder.T (0%num) lo_module_0_ports lo_module_0_stmts).
Proof. reflexivity. Qed.
Lemma tlb2_failure_instance_free : instance_free lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoVerification.LoVerification.complete_types A2C.type_env TE.vtyp A2C.value.

Lemma tlb2_enable_expr_true choices phase state :
 Store.acc (4227%num) (A2C.current_values state) = [::true] ->
 Store.acc (4231%num) (A2C.current_values state) = [::true] ->
 A2P.expr_true choices phase [::] (A2F.PropertyEnable 2) lo_module_0_ports lo_module_0_stmts lo_assert_2_enable state.
Proof.
 move=> Enable Gate. unfold A2P.expr_true.
 change (A2L.type_of_fexpr lo_assert_2_enable tlb2_canonical_types = Fuint 1 /\
 A2F.formal_value choices phase [::] (A2F.PropertyEnable 2) lo_assert_2_enable
 (A2C.current_values state) tlb2_canonical_types = Some [::true]).
 split.
 - cbn [lo_assert_2_enable A2L.type_of_fexpr].
   rewrite tlb2_canonical_register_type tlb2_canonical_gate_type. reflexivity.
 - rewrite (A2F.invalid_free_value lo_assert_2_enable choices phase [::] (A2F.PropertyEnable 2)
   (A2C.current_values state) tlb2_canonical_types Logic.eq_refl).
   apply (f_equal (@Some (seq bool))). cbn [lo_assert_2_enable]. rewrite !value_binary.
   cbn [A2L.type_of_fexpr]. rewrite tlb2_canonical_register_type tlb2_canonical_gate_type.
   rewrite !tlb_value_ref !tlb_value_literal Enable Gate. reflexivity.
Qed.

Theorem tlb2_original_property_false_from_actual_root choices phase states state :
 A2C.state_at [::] states = Some state ->
 Store.acc (4227%num) (A2C.current_values state) = [::true] ->
 Store.acc (4231%num) (A2C.current_values state) = [::true] ->
 Store.acc (4230%num) (A2C.current_values state) = [::false] ->
 ~ lo_assert_dtlb_tlbExec_assert_2 choices phase states.
Proof.
 move=> Root Enable Gate Predicate Claimed.
 unfold lo_assert_dtlb_tlbExec_assert_2 in Claimed.
 have Local := (proj1 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 2 choices phase lo_assert_2_enable lo_assert_2_predicate states
 tlb2_failure_root_lookup tlb2_failure_instance_free)) Claimed.
 rewrite Root in Local.
 have [_ Value] := Local (tlb2_enable_expr_true choices phase state Enable Gate).
 change (Some (Store.acc (4230%num) (A2C.current_values state)) = Some [::true]) in Value.
 rewrite Predicate in Value. discriminate Value.
Qed.
Print Assumptions tlb2_enable_expr_true.
Print Assumptions tlb2_original_property_false_from_actual_root.
