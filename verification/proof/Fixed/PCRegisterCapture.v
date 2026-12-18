From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRFRegisterFacts TLBRegisterProjection LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution.
Module PCRegisterCapture.
Import ActualRegisterLane.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma lane_driver_value {choices phase previous inputs states} (view:ActualFlatEdgeView.edge_view choices phase previous inputs states)
 identifier width clk decl_prefix decl_suffix drive_prefix drive_suffix body :
 lo_module_0_stmts = decl_prefix ++ @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register identifier width clk)::decl_suffix ->
 lo_module_0_stmts = drive_prefix ++ @Sfcnct VarOrder.T identifier body::drive_suffix ->
 identifier \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts ->
 all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier) decl_prefix = true -> all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier) decl_suffix = true ->
 all (register_outside identifier) drive_suffix = true ->
 exists word, LoFormalExpr.LoFormalExpr.formal_value choices phase [::] (LoFormalExpr.LoFormalExpr.ConnectionBody identifier) body (lane_store view) (ActualFlatEdgeView.view_types view) = Some word /\
 Store.acc identifier (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint width) word.
Proof.
 move=> Declaration Driver Member Before After Tail.
 have Drives := ActualFlatEdgeView.view_drives view. rewrite {1}Driver in Drives.
 have [word [Ready [Value Raw]]] := register_drives_connection_projection choices phase [::]
 drive_prefix drive_suffix (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts) (ActualFlatEdgeView.view_known view) (lane_store view)
 (ActualFlatEdgeView.view_types view) (ActualFlatEdgeView.view_initial_regs view) (ActualFlatEdgeView.view_raw_regs view) identifier body Member Tail Drives.
 have Fits := ActualFlatEdgeView.view_fits view. rewrite Declaration in Fits.
 have Next := LoRFRegisterFacts.LoRFRegisterFacts.reset_and_fit_inactive_self choices phase [::] decl_prefix decl_suffix (ActualFlatEdgeView.view_known view)
 (lane_store view) (ActualFlatEdgeView.view_types view) (ActualFlatEdgeView.view_raw_regs view) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.view_state view)) identifier width clk Before After Fits.
 exists word. split; first exact Value. by rewrite Next Raw.
Qed.
Lemma node_legacy choices phase path te store sink body :
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink body -> firrtl.LoFormalExpr.LoFormalExpr.invalid_free body = true ->
 TE.vtyp sink te = firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te /\
 Store.acc sink store = firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te) (firrtl.LoCircuit.LoCircuit.value body store te).
Proof.
 move=> [Typ [word [Value Sink]]] Free. split; first exact Typ.
 rewrite (firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value _ choices phase path (firrtl.LoFormalExpr.LoFormalExpr.NodeBody sink) store te Free) in Value.
 inversion Value; subst word. exact Sink.
Qed.
Lemma value_mux condition left right store te :
 firrtl.LoCircuit.LoCircuit.value (@Emux VarOrder.T condition left right) store te =
 match firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr left te,firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr right te with
 | Fuint a,Fuint b => if ~~is_zero(firrtl.LoCircuit.LoCircuit.value condition store te)
   then zext (Nat.max a b-a) (firrtl.LoCircuit.LoCircuit.value left store te)
   else zext (Nat.max a b-b) (firrtl.LoCircuit.LoCircuit.value right store te)
 | Fsint a,Fsint b => if ~~is_zero(firrtl.LoCircuit.LoCircuit.value condition store te)
   then sext (Nat.max a b-a) (firrtl.LoCircuit.LoCircuit.value left store te)
   else sext (Nat.max a b-b) (firrtl.LoCircuit.LoCircuit.value right store te)
 | _,_ => [::] end.
Proof.
 unfold firrtl.LoCircuit.LoCircuit.value. simpl.
 destruct (expression_without_memory_preserves_register_store condition Store.empty store te) as [cv EC].
 destruct (expression_without_memory_preserves_register_store left Store.empty store te) as [lv EL].
 destruct (expression_without_memory_preserves_register_store right Store.empty store te) as [rv ER].
 rewrite EC EL ER. destruct (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr left te); destruct (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr right te); reflexivity.
Qed.
Lemma value_ref identifier store te : firrtl.LoCircuit.LoCircuit.value (@Eref VarOrder.T identifier) store te = Store.acc identifier store.
Proof. reflexivity. Qed.
Lemma lane_enabled_capture {choices phase previous inputs states} (view:ActualFlatEdgeView.edge_view choices phase previous inputs states)
 identifier width clk node enable source decl_prefix decl_suffix drive_prefix drive_suffix :
 lo_module_0_stmts = decl_prefix ++ @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register identifier width clk)::decl_suffix ->
 lo_module_0_stmts = drive_prefix ++ @Sfcnct VarOrder.T identifier (@Eref VarOrder.T node)::drive_suffix ->
 identifier \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts ->
 all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier) decl_prefix = true -> all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier) decl_suffix = true ->
 all (register_outside identifier) drive_suffix = true ->
 List.In (@Snode VarOrder.T node (@Emux VarOrder.T (@Eref VarOrder.T enable)
 (@Eref VarOrder.T source) (@Eref VarOrder.T identifier))) (LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp identifier (ActualFlatEdgeView.view_types view) = Fuint width -> TE.vtyp source (ActualFlatEdgeView.view_types view) = Fuint width ->
 is_zero (Store.acc enable (lane_store view)) = false ->
 Store.acc identifier (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint width) (Store.acc source (lane_store view)).
Proof.
 move=> Declaration Driver Member Before After Tail Node RegisterType SourceType Enable.
 have [word [Value Next]] := lane_driver_value view identifier width clk decl_prefix decl_suffix drive_prefix drive_suffix
 (@Eref VarOrder.T node) Declaration Driver Member Before After Tail.
 change (Some (Store.acc node (lane_store view)) = Some word) in Value.
 have Word := Some_inj Value. rewrite -Word in Next.
 have Equation := ActualFlatEdgeView.view_nodes view node _ Node.
 have [Typ Sink] := node_legacy choices phase [::] (ActualFlatEdgeView.view_types view) (lane_store view) _ _ Equation Logic.eq_refl.
 rewrite value_mux in Sink. cbn [LoFirrtl.type_of_fexpr] in Sink.
 rewrite SourceType RegisterType !value_ref Enable maxnn Nat.max_id subnn zext0 in Sink.
 rewrite Next Sink. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Lemma lane_disabled_hold {choices phase previous inputs states} (view:ActualFlatEdgeView.edge_view choices phase previous inputs states)
 identifier width clk node enable source decl_prefix decl_suffix drive_prefix drive_suffix :
 lo_module_0_stmts = decl_prefix ++ @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register identifier width clk)::decl_suffix ->
 lo_module_0_stmts = drive_prefix ++ @Sfcnct VarOrder.T identifier (@Eref VarOrder.T node)::drive_suffix ->
 identifier \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts ->
 all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier) decl_prefix = true -> all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier) decl_suffix = true ->
 all (register_outside identifier) drive_suffix = true ->
 List.In (@Snode VarOrder.T node (@Emux VarOrder.T (@Eref VarOrder.T enable)
 (@Eref VarOrder.T source) (@Eref VarOrder.T identifier))) (LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp identifier (ActualFlatEdgeView.view_types view) = Fuint width -> TE.vtyp source (ActualFlatEdgeView.view_types view) = Fuint width ->
 is_zero (Store.acc enable (lane_store view)) = true ->
 Store.acc identifier (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint width) (Store.acc identifier (lane_store view)).
Proof.
 move=> Declaration Driver Member Before After Tail Node RegisterType SourceType Enable.
 have [word [Value Next]] := lane_driver_value view identifier width clk decl_prefix decl_suffix drive_prefix drive_suffix
 (@Eref VarOrder.T node) Declaration Driver Member Before After Tail.
 change (Some (Store.acc node (lane_store view)) = Some word) in Value.
 have Word := Some_inj Value. rewrite -Word in Next.
 have Equation := ActualFlatEdgeView.view_nodes view node _ Node.
 have [Typ Sink] := node_legacy choices phase [::] (ActualFlatEdgeView.view_types view) (lane_store view) _ _ Equation Logic.eq_refl.
 rewrite value_mux in Sink. cbn [LoFirrtl.type_of_fexpr] in Sink.
 rewrite SourceType RegisterType !value_ref Enable maxnn Nat.max_id subnn !zext0 in Sink.
 rewrite Next Sink. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Print Assumptions lane_disabled_hold.
Print Assumptions lane_enabled_capture.
Print Assumptions lane_driver_value.
End PCRegisterCapture.
