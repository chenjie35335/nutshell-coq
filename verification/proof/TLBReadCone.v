From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts TLBReadContract.
Module NC := LoCircuit.LoCircuit.
Module NF := LoFormalExpr.LoFormalExpr.
Module NN := LoFormalNodeEquations.LoFormalNodeEquations.
Module NL := LoFirrtl.
Lemma tlb_node_legacy choices phase path te store sink body :
 NN.final_node_equation choices phase path te store sink body ->
 NF.invalid_free body = true ->
 TE.vtyp sink te = NL.type_of_fexpr body te /\
 Store.acc sink store = NC.fit (NL.type_of_fexpr body te) (NC.value body store te).
Proof.
 move=> [NodeType [word [Value Sink]]] Free. split; [exact NodeType|].
 rewrite (NF.invalid_free_value body choices phase path (NF.NodeBody sink) store te Free) in Value.
 have Equal := Some_inj Value. rewrite Equal. exact Sink.
Qed.
Lemma tlb_value_ref identifier store te : NC.value (@Eref VarOrder.T identifier) store te = Store.acc identifier store.
Proof. reflexivity. Qed.
Lemma tlb_value_literal typ word store te :
 NC.value (@Econst VarOrder.T typ word) store te =
 match typ with Fuint width => zext (width - size word) word | Fsint width => sext (width - size word) word | _ => word end.
Proof. reflexivity. Qed.
Lemma tlb_value_mux_one c a b store te :
 NL.type_of_fexpr a te = Fuint 1 -> NL.type_of_fexpr b te = Fuint 1 ->
 NC.value (@Emux VarOrder.T c a b) store te =
 if is_zero (NC.value c store te) then NC.value b store te else NC.value a store te.
Proof.
 move=> Ta Tb. unfold NC.value. cbn [NL.eval_fexpr].
 destruct (expression_without_memory_preserves_register_store c Store.empty store te) as [vc Ec].
 destruct (expression_without_memory_preserves_register_store a Store.empty store te) as [va Ea].
 destruct (expression_without_memory_preserves_register_store b Store.empty store te) as [vb Eb].
 rewrite Ec Ea Eb Ta Tb.
 change ((if ~~ is_zero vc then zext 0 va else zext 0 vb) = (if is_zero vc then vb else va)).
 rewrite !zext0. destruct (is_zero vc); reflexivity.
Qed.
Definition tlb_read_live_equations choices phase path te store :=
 List.Forall (fun st => match st with Snode sink body => NN.final_node_equation choices phase path te store sink body | _ => False end) tlb_read_cone.

(* A conditional cycle contract, not an added environment assumption. *)
Theorem tlb_non_read_response_values choices phase path te store :
 TE.vtyp (4298%num) te = Fuint 3 ->
 TE.vtyp (3644%num) te = Fuint 1 ->
 TE.vtyp (3607%num) te = Fuint 1 ->
 Store.acc (4298%num) store = [::false;false;true] ->
 Store.acc (3644%num) store = [::true] ->
 Store.acc (3607%num) store = [::true] ->
 tlb_read_live_equations choices phase path te store ->
 Store.acc (4282%num) store = [::true] /\ Store.acc (4280%num) store = [::false].
Proof.
 move=> StateType ReadyType ValidType State Ready Valid Equations.
 inversion Equations as [|a0 l0 E0 Tail0]; subst.
 inversion Tail0 as [|a1 l1 E1 Tail1]; subst.
 inversion Tail1 as [|a2 l2 E2 Tail2]; subst.
 inversion Tail2 as [|a3 l3 E3 Tail3]; subst.
 inversion Tail3 as [|a4 l4 E4 Tail4]; subst.
 inversion Tail4 as [|a5 l5 E5 Tail5]; subst.
 inversion Tail5 as [|a6 l6 E6 Tail6]; subst.
 inversion Tail6 as [|a7 l7 E7 Tail7]; subst.
 inversion Tail7 as [|a8 l8 E8 Tail8]; subst.
 inversion Tail8 as [|a9 l9 E9 Tail9]; subst.
 inversion Tail9 as [|a10 l10 E10 Tail10]; subst.
 have [T0 V0] := tlb_node_legacy choices phase path te store _ _ E0 Logic.eq_refl.
 have [T1 V1] := tlb_node_legacy choices phase path te store _ _ E1 Logic.eq_refl.
 have [T2 V2] := tlb_node_legacy choices phase path te store _ _ E2 Logic.eq_refl.
 have [T3 V3] := tlb_node_legacy choices phase path te store _ _ E3 Logic.eq_refl.
 have [T4 V4] := tlb_node_legacy choices phase path te store _ _ E4 Logic.eq_refl.
 have [T5 V5] := tlb_node_legacy choices phase path te store _ _ E5 Logic.eq_refl.
 have [T6 V6] := tlb_node_legacy choices phase path te store _ _ E6 Logic.eq_refl.
 have [T7 V7] := tlb_node_legacy choices phase path te store _ _ E7 Logic.eq_refl.
 have [T8 V8] := tlb_node_legacy choices phase path te store _ _ E8 Logic.eq_refl.
 have [T9 V9] := tlb_node_legacy choices phase path te store _ _ E9 Logic.eq_refl.
 have [T10 V10] := tlb_node_legacy choices phase path te store _ _ E10 Logic.eq_refl.
 cbn [lo_module_0_stmt_59704 lo_module_0_stmt_59734 lo_module_0_stmt_59735 lo_module_0_stmt_59736 lo_module_0_stmt_59910 lo_module_0_stmt_60051 lo_module_0_stmt_60052 lo_module_0_stmt_60087 lo_module_0_stmt_60103 lo_module_0_stmt_60120 lo_module_0_stmt_60580 NL.type_of_fexpr] in T0,T1,T2,T3,T4,T5,T6,T7,T8,T9,T10.
 rewrite ?StateType ?ReadyType ?ValidType  in T0.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 in T1.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 in T2.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 in T3.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 in T4.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 in T5.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 in T6.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 in T7.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 in T8.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 in T9.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 in T10.
 cbn [lo_module_0_stmt_59704 lo_module_0_stmt_59734 lo_module_0_stmt_59735 lo_module_0_stmt_59736 lo_module_0_stmt_59910 lo_module_0_stmt_60051 lo_module_0_stmt_60052 lo_module_0_stmt_60087 lo_module_0_stmt_60103 lo_module_0_stmt_60120 lo_module_0_stmt_60580] in V0,V1,V2,V3,V4,V5,V6,V7,V8,V9,V10.
 rewrite value_binary in V0.
 cbn [NL.type_of_fexpr] in V0.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?tlb_value_ref ?tlb_value_literal ?State ?Ready ?Valid in V0.
 change (Store.acc (5017%num) store = [::false]) in V0.
 rewrite value_binary in V1.
 cbn [NL.type_of_fexpr] in V1.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?tlb_value_ref ?tlb_value_literal ?State ?Ready ?Valid in V1.
 change (Store.acc (5042%num) store = [::false]) in V1.
 rewrite value_binary in V2.
 cbn [NL.type_of_fexpr] in V2.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?tlb_value_ref ?tlb_value_literal ?State ?Ready ?Valid in V2.
 change (Store.acc (5059%num) store = [::false]) in V2.
 rewrite value_binary in V3.
 cbn [NL.type_of_fexpr] in V3.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?tlb_value_ref ?tlb_value_literal ?State ?Ready ?Valid in V3.
 change (Store.acc (5093%num) store = [::true]) in V3.
 rewrite value_binary in V4.
 cbn [NL.type_of_fexpr] in V4.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?tlb_value_ref ?tlb_value_literal ?State ?Ready ?Valid in V4.
 change (Store.acc (4282%num) store = [::true]) in V4.
 cbn [NL.type_of_fexpr] in V5.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?tlb_value_ref ?tlb_value_literal ?State ?Ready ?Valid in V5.
 change (Store.acc (5029%num) store = [::false]) in V5.
 rewrite tlb_value_mux_one in V6; try exact T0.
 cbn [NL.type_of_fexpr] in V6.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?tlb_value_ref ?tlb_value_literal ?State ?Ready ?Valid in V6.
 rewrite ?V0 ?V1 ?V2 ?V3 ?V4 ?V5 in V6.
 change (Store.acc (5074%num) store = [::true]) in V6.
 rewrite tlb_value_mux_one in V7; try exact T0.
 cbn [NL.type_of_fexpr] in V7.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?tlb_value_ref ?tlb_value_literal ?State ?Ready ?Valid in V7.
 rewrite ?V0 ?V1 ?V2 ?V3 ?V4 ?V5 ?V6 in V7.
 change (Store.acc (5053%num) store = [::false]) in V7.
 rewrite tlb_value_mux_one in V8; try exact T0.
 cbn [NL.type_of_fexpr] in V8.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?tlb_value_ref ?tlb_value_literal ?State ?Ready ?Valid in V8.
 rewrite ?V0 ?V1 ?V2 ?V3 ?V4 ?V5 ?V6 ?V7 in V8.
 change (Store.acc (5028%num) store = [::false]) in V8.
 rewrite tlb_value_mux_one in V9; try exact T0.
 cbn [NL.type_of_fexpr] in V9.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?tlb_value_ref ?tlb_value_literal ?State ?Ready ?Valid in V9.
 rewrite ?V0 ?V1 ?V2 ?V3 ?V4 ?V5 ?V6 ?V7 ?V8 in V9.
 change (Store.acc (4591%num) store = [::false]) in V9.
 cbn [NL.type_of_fexpr] in V10.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?tlb_value_ref ?tlb_value_literal ?State ?Ready ?Valid in V10.
 split; [exact V4|]. rewrite V10 V9. reflexivity.
 all: cbn [NL.type_of_fexpr]; rewrite ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10; reflexivity.
Qed.
Print Assumptions tlb_non_read_response_values.

Theorem tlb_read_live_driver_types choices phase path te store :
 TE.vtyp (4298%num) te = Fuint 3 ->
 TE.vtyp (3644%num) te = Fuint 1 ->
 TE.vtyp (3607%num) te = Fuint 1 ->
 tlb_read_live_equations choices phase path te store ->
 TE.vtyp (4282%num) te = Fuint 1 /\ TE.vtyp (4280%num) te = Fuint 1.
Proof.
 move=> StateType ReadyType ValidType Equations.
 inversion Equations as [|a0 l0 E0 Tail0]; subst.
 inversion Tail0 as [|a1 l1 E1 Tail1]; subst.
 inversion Tail1 as [|a2 l2 E2 Tail2]; subst.
 inversion Tail2 as [|a3 l3 E3 Tail3]; subst.
 inversion Tail3 as [|a4 l4 E4 Tail4]; subst.
 inversion Tail4 as [|a5 l5 E5 Tail5]; subst.
 inversion Tail5 as [|a6 l6 E6 Tail6]; subst.
 inversion Tail6 as [|a7 l7 E7 Tail7]; subst.
 inversion Tail7 as [|a8 l8 E8 Tail8]; subst.
 inversion Tail8 as [|a9 l9 E9 Tail9]; subst.
 inversion Tail9 as [|a10 l10 E10 Tail10]; subst.
 have [T0 V0] := tlb_node_legacy choices phase path te store _ _ E0 Logic.eq_refl.
 have [T1 V1] := tlb_node_legacy choices phase path te store _ _ E1 Logic.eq_refl.
 have [T2 V2] := tlb_node_legacy choices phase path te store _ _ E2 Logic.eq_refl.
 have [T3 V3] := tlb_node_legacy choices phase path te store _ _ E3 Logic.eq_refl.
 have [T4 V4] := tlb_node_legacy choices phase path te store _ _ E4 Logic.eq_refl.
 have [T5 V5] := tlb_node_legacy choices phase path te store _ _ E5 Logic.eq_refl.
 have [T6 V6] := tlb_node_legacy choices phase path te store _ _ E6 Logic.eq_refl.
 have [T7 V7] := tlb_node_legacy choices phase path te store _ _ E7 Logic.eq_refl.
 have [T8 V8] := tlb_node_legacy choices phase path te store _ _ E8 Logic.eq_refl.
 have [T9 V9] := tlb_node_legacy choices phase path te store _ _ E9 Logic.eq_refl.
 have [T10 V10] := tlb_node_legacy choices phase path te store _ _ E10 Logic.eq_refl.
 cbn [lo_module_0_stmt_59704 lo_module_0_stmt_59734 lo_module_0_stmt_59735 lo_module_0_stmt_59736 lo_module_0_stmt_59910 lo_module_0_stmt_60051 lo_module_0_stmt_60052 lo_module_0_stmt_60087 lo_module_0_stmt_60103 lo_module_0_stmt_60120 lo_module_0_stmt_60580 NL.type_of_fexpr] in T0,T1,T2,T3,T4,T5,T6,T7,T8,T9,T10.
 rewrite ?StateType ?ReadyType ?ValidType  in T0.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 in T1.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 in T2.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 in T3.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 in T4.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 in T5.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 in T6.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 in T7.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 in T8.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 in T9.
 rewrite ?StateType ?ReadyType ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 in T10.
 split; [exact T4|exact T10].
Qed.
Print Assumptions tlb_read_live_driver_types.
