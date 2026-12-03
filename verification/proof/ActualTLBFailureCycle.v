From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualTLBRegisterProjection ActualTLBResetProjection LoRFRegisterFacts NutCoreStatic LoInputKeys LoEvalInputs ActualTLBTypes TLBReadCone TLBReadContract TLBAssertion2Failure LoExpressionFacts.
Module CC := LoCircuit.LoCircuit.
Module CR := LoFormalCircuit.LoFormalCircuit.
Module CF := LoFormalExpr.LoFormalExpr.
Module CE := LoRFRegisterFacts.LoRFRegisterFacts.
Strategy -100 [tlb_actual_reg_ids].
Lemma tlb_cycle_root_lookup :
 CC.find_module (0%num) [::lo_module_0] = Some (@FInmod VarOrder.T (0%num) lo_module_0_ports lo_module_0_stmts).
Proof. reflexivity. Qed.
Module CN := LoFormalNodeEquations.LoFormalNodeEquations.
Strategy -100 [nut_initial_known nut_pending].
Lemma tlb_read_positions_valid : all (fun n => n < size lo_module_0_stmts) tlb_read_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb_cycle_nth_member {A} (fallback : A) ss n : n < size ss -> List.In (nth fallback ss n) ss.
Proof.
 revert n. induction ss as [|head tail IH]; intros [|n] Bound; try discriminate.
 - left. reflexivity.
 - right. exact (IH n Bound).
Qed.
Lemma tlb_live_node_member statement : List.In statement tlb_read_cone -> List.In statement lo_module_0_stmts.
Proof.
 rewrite <- tlb_read_actual_ast. move=> Member.
 apply List.in_map_iff in Member as [position [Equal Position]]. subst statement.
 apply tlb_cycle_nth_member. exact (input_all_member _ _ tlb_read_positions_valid position Position).
Qed.
Lemma tlb_live_member_node statement : List.In statement tlb_read_cone ->
 exists sink body, statement = @Snode VarOrder.T sink body.
Proof.
 move=> Member. cbn [tlb_read_cone] in Member.
 repeat destruct Member as [Equal|Member]; try contradiction; subst statement; do 2 eexists; reflexivity.
Qed.
Lemma tlb_node_pending statements sink body : List.In (@Snode VarOrder.T sink body) statements ->
 List.In (@Snode VarOrder.T sink body) (CC.pending statements).
Proof. move=> Member. unfold CC.pending. apply List.filter_In. split; [exact Member|reflexivity]. Qed.
Lemma tlb_nonread_ports_unique : uniq (map CC.port_id lo_module_0_ports) = true.
Proof. vm_compute. reflexivity. Qed.
Definition tlb2_actual_checker_stmts : seq CC.stmt :=
 [::lo_module_0_stmt_59913;lo_module_0_stmt_59914;lo_module_0_stmt_59915].
Definition tlb2_actual_checker_positions : seq nat := [::59913;59914;59915].
Lemma tlb2_actual_checker_slice : map (fun n => nth (@Sskip VarOrder.T) lo_module_0_stmts n)
 tlb2_actual_checker_positions = tlb2_actual_checker_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb2_actual_checker_bounds : all (fun n => n < size lo_module_0_stmts) tlb2_actual_checker_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb2_actual_checker_member statement : List.In statement tlb2_actual_checker_stmts -> List.In statement lo_module_0_stmts.
Proof.
 rewrite <- tlb2_actual_checker_slice. move=> Member.
 apply List.in_map_iff in Member as [position [Equal Position]]. subst statement.
 apply tlb_cycle_nth_member. exact (input_all_member _ _ tlb2_actual_checker_bounds position Position).
Qed.
Lemma tlb2_checker_member_node statement : List.In statement tlb2_actual_checker_stmts ->
 exists sink body, statement = @Snode VarOrder.T sink body.
Proof.
 move=> Member. cbn [tlb2_actual_checker_stmts] in Member.
 destruct Member as [Equal|[Equal|[Equal|Empty]]]; try contradiction; subst statement; do 2 eexists; reflexivity.
Qed.
Lemma tlb2_value_cast_uint_ref identifier store te :
 CC.value (@Ecast VarOrder.T AsUInt (@Eref VarOrder.T identifier)) store te = Store.acc identifier store.
Proof. reflexivity. Qed.
Local Opaque lo_module_0_stmts CC.pending CC.reg_ids CC.type_env.
Local Opaque CN.targets_disjoint_known CN.pending_targets List.In TE.vtyp.
Theorem tlb_actual_checker_false_from_current_registers choices phase previous sample states :
 CR.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
 exists state, CC.state_at [::] states = Some state /\
 (Store.acc (4227%num) (CC.current_values state) = [::true] ->
  Store.acc (4281%num) (CC.current_values state) = [::false] ->
  Store.acc (3623%num) (CC.current_values state) = [::false] ->
  ~ lo_assert_dtlb_tlbExec_assert_2 choices phase states).
Proof.
 move=> Run.
 have [state [Root Snapshot]] := CE.eval_module_edge_snapshot choices phase 1 [::lo_module_0]
 (0%num) [::] previous sample states Run.
 destruct Snapshot as [ports [statements [initial_store [initial_regs [final_types [known
 [children [raw_regs [Lookup [Initialize [Settle [Drives Fits]]]]]]]]]]]].
 rewrite tlb_cycle_root_lookup in Lookup.
 have Equal := Some_inj Lookup.
 have PortsEqual := f_equal (fun m : CC.modul => match m with FInmod _ ps _ | FExmod _ ps _ => ps end) Equal.
 have StatementsEqual := f_equal (fun m : CC.modul => match m with FInmod _ _ ss | FExmod _ _ ss => ss end) Equal.
 change (lo_module_0_ports = ports) in PortsEqual.
 change (lo_module_0_stmts = statements) in StatementsEqual. subst ports statements.
 have ValidSample : CC.valid_sample lo_module_0_ports sample = true.
 { eapply successful_eval_valid_sample; [exact tlb_cycle_root_lookup|exact Run]. }
 pose proof (@targets_disjoint_valid_sample nut_pending lo_module_0_ports sample (NSC.reg_ids lo_module_0_stmts)) as Transport.
 specialize (Transport tlb_nonread_ports_unique).
 specialize (Transport ValidSample).
 specialize (Transport nut_pending_targets_disjoint_initial_known).
 have Types : forall identifier typ, List.In (identifier,typ) tlb_cycle_fields -> TE.vtyp identifier final_types = typ.
 { eapply tlb_successful_settle_field_types. exact Settle. }
 have StateType : TE.vtyp (4298%num) final_types = Fuint 3.
 { apply Types. left. reflexivity. }
 have ReadyType : TE.vtyp (3644%num) final_types = Fuint 1.
 { apply Types. right. left. reflexivity. }
 have ValidType : TE.vtyp (3607%num) final_types = Fuint 1.
 { apply Types. right. right. left. reflexivity. }
 have ResetType : TE.vtyp (3623%num) final_types = Fuint 1.
 { apply Types. right. right. right. left. reflexivity. }
 have RegisterType : TE.vtyp (4281%num) final_types = Fuint 1.
 { apply Types. right. right. right. right. right. left. reflexivity. }
 have Checker : List.Forall (fun statement => match statement with
 | Snode sink body => CN.final_node_equation choices phase [::] final_types (CC.current_values state) sink body
 | _ => False end) tlb2_actual_checker_stmts.
 { apply List.Forall_forall. move=> statement Member.
   have [sink [body Node]] := tlb2_checker_member_node statement Member. subst statement.
   eapply CN.successful_settle_node_equations;
    [exact Settle|exact nut_pending_targets_nodup|exact Transport|].
   apply tlb_node_pending. exact (tlb2_actual_checker_member _ Member). }
 inversion Checker as [|a0 l0 E0 Tail0]; subst.
 inversion Tail0 as [|a1 l1 E1 Tail1]; subst.
 inversion Tail1 as [|a2 l2 E2 Tail2]; subst.
 have [T0 V0] := tlb_node_legacy choices phase [::] final_types (CC.current_values state) _ _ E0 Logic.eq_refl.
 have [T1 V1] := tlb_node_legacy choices phase [::] final_types (CC.current_values state) _ _ E1 Logic.eq_refl.
 have [T2 V2] := tlb_node_legacy choices phase [::] final_types (CC.current_values state) _ _ E2 Logic.eq_refl.
 cbn [lo_module_0_stmt_59913 lo_module_0_stmt_59914 lo_module_0_stmt_59915 NL.type_of_fexpr] in T0,T1,T2.
 rewrite ResetType in T1.
 cbn [lo_module_0_stmt_59913 lo_module_0_stmt_59914 lo_module_0_stmt_59915] in V0,V1,V2.
 rewrite value_binary in V0,V2.
 cbn [NL.type_of_fexpr] in V0,V1,V2.
 rewrite RegisterType !tlb_value_ref !tlb_value_literal in V0.
 rewrite ResetType tlb2_value_cast_uint_ref in V1.
 rewrite ?value_binary in V2. cbn [NL.type_of_fexpr] in V2.
 rewrite ?T1 ?tlb_value_ref ?tlb_value_literal in V2.
 exists state. split; [exact Root|]. move=> Enable Register Reset.
 rewrite Register in V0. change (Store.acc (4230%num) (CC.current_values state) = [::false]) in V0.
 rewrite Reset in V1. change (Store.acc (5216%num) (CC.current_values state) = [::false]) in V1.
 rewrite V1 in V2. change (Store.acc (4231%num) (CC.current_values state) = [::true]) in V2.
 exact (tlb2_original_property_false_from_actual_root choices phase states state Root Enable V2 V0).
Qed.
Print Assumptions tlb_actual_checker_false_from_current_registers.
