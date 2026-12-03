From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualTLBRegisterProjection ActualTLBResetProjection LoRFRegisterFacts NutCoreStatic LoInputKeys LoEvalInputs ActualTLBTypes TLBReadCone TLBReadContract.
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
Definition tlb_non_read_response (state : CC.module_state) : Prop :=
 Store.acc (4298%num) (CC.current_values state) = [::false;false;true] /\
 Store.acc (3644%num) (CC.current_values state) = [::true] /\
 Store.acc (3607%num) (CC.current_values state) = [::true] /\
 Store.acc (3623%num) (CC.current_values state) = [::false].
Local Opaque lo_module_0_stmts CC.pending CC.reg_ids CC.type_env.
Local Opaque CN.targets_disjoint_known CN.pending_targets List.In TE.vtyp.
Theorem tlb_actual_non_read_response_next_registers choices phase previous sample states :
 CR.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
 exists state, CC.state_at [::] states = Some state /\
 (tlb_non_read_response state ->
 Store.acc (4227%num) (CC.next_registers state) = [::true] /\
 Store.acc (4281%num) (CC.next_registers state) = [::false]).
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
 have Cone : tlb_read_live_equations choices phase [::] final_types (CC.current_values state).
 { unfold tlb_read_live_equations. apply List.Forall_forall. move=> statement Member.
   have [sink [body EqualNode]] := tlb_live_member_node statement Member.
   subst statement.
   eapply CN.successful_settle_node_equations;
    [exact Settle|exact nut_pending_targets_nodup|exact Transport|].
   apply tlb_node_pending. exact (tlb_live_node_member _ Member). }
 have [FireType ReadType] := tlb_read_live_driver_types choices phase [::] final_types (CC.current_values state)
 StateType ReadyType ValidType Cone.
 exists state. split; [exact Root|].
 move=> [State [Ready [Valid Reset]]].
 have [Fire Read] := tlb_non_read_response_values choices phase [::] final_types (CC.current_values state)
 StateType ReadyType ValidType State Ready Valid Cone.
 have [enable_word [_ [EnableValue EnableRaw]]] := tlb_full_enable_register_driver_projection
 choices phase [::] known (CC.current_values state) final_types initial_regs raw_regs Drives.
 have [valid_word [_ [ValidValue ValidRaw]]] := tlb_full_valid_register_driver_projection
 choices phase [::] known (CC.current_values state) final_types initial_regs raw_regs Drives.
 rewrite (CF.invalid_free_value tlb_enable_driver_body choices phase [::] (CF.ConnectionBody (4227%num))
 (CC.current_values state) final_types Logic.eq_refl) in EnableValue.
 rewrite (CF.invalid_free_value tlb_valid_driver_body choices phase [::] (CF.ConnectionBody (4281%num))
 (CC.current_values state) final_types Logic.eq_refl) in ValidValue.
 have EnableLegacy := Some_inj EnableValue.
 have ValidLegacy := Some_inj ValidValue.
 rewrite <- EnableLegacy in EnableRaw. rewrite <- ValidLegacy in ValidRaw.
 have EnableNext := tlb_full_enable_reset_projection choices phase [::] known
 (CC.current_values state) final_types raw_regs (CC.next_registers state) Fits.
 have ValidNext := tlb_full_valid_reset_projection choices phase [::] known
 (CC.current_values state) final_types raw_regs (CC.next_registers state) Fits.
 have EnableBody : CC.value tlb_enable_driver_body (CC.current_values state) final_types = [::true].
 { change (CC.value (@Emux VarOrder.T (@Eref VarOrder.T (3623%num)) (Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T (4282%num))) (CC.current_values state) final_types = [::true]).
   rewrite tlb_value_mux_one; [|reflexivity|exact FireType].
   rewrite !tlb_value_ref Reset. exact Fire. }
 have ValidBody : CC.value tlb_valid_driver_body (CC.current_values state) final_types = [::false].
 { change (CC.value (@Emux VarOrder.T (@Eref VarOrder.T (3623%num)) (Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T (4280%num))) (CC.current_values state) final_types = [::false]).
   rewrite tlb_value_mux_one; [|reflexivity|exact ReadType].
   rewrite !tlb_value_ref Reset. exact Read. }
 split.
 - rewrite EnableNext EnableRaw EnableBody. reflexivity.
 - rewrite ValidNext ValidRaw ValidBody. reflexivity.
Qed.
Print Assumptions tlb_actual_non_read_response_next_registers.
