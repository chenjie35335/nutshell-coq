From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalSnapshots LoFormalNodeEquations.
From NutProof Require Import NutCoreModel X0ConnectionEquations X0Cone X0TypeEnvironment
 NutCoreStatic LoInputKeys LoRunObservation LoRootInstances LoEvalInputs LoExpressionFacts.
Module OX_C := LoCircuit.LoCircuit.
Module OX_R := LoFormalCircuit.LoFormalCircuit.
Module OX_F := LoFormalExpr.LoFormalExpr.
Module OX_P := LoFormalVerification.LoFormalVerification.
Module OX_S := LoFormalSnapshots.LoFormalSnapshots.
Module OX_N := LoFormalNodeEquations.LoFormalNodeEquations.
Module OX_X := X0ConnectionEquations.X0ConnectionEquations.
Module OX_T := X0TypeEnvironment.X0TypeEnvironment.
Module OX_L := LoFirrtl.
Module OX_Q := X0Cone.X0Cone.
Strategy -100 [nut_initial_known nut_pending].
Lemma x0_top_lookup : OX_C.find_module (0%num) [::lo_module_0] =
 Some (@FInmod VarOrder.T (0%num) lo_module_0_ports lo_module_0_stmts).
Proof. reflexivity. Qed.
Lemma x0_port_identifiers_unique : uniq (map OX_C.port_id lo_module_0_ports) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma x0_instance_free : instance_free lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Definition x0_positions : seq nat := [::16544;16637;56284;56630;55758;55878;55678;54602;51622;51717;54027;54454;55386].
Lemma x0_actual_slice : map (fun index => nth (@Sskip VarOrder.T) lo_module_0_stmts index) x0_positions = OX_Q.x0_cone.
Proof. vm_compute. reflexivity. Qed.
Lemma x0_positions_bounded : all (fun index => index < size lo_module_0_stmts) x0_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma nth_list_member (A:Type) (fallback:A) ss index : index < size ss -> List.In (nth fallback ss index) ss.
Proof. elim: ss index => [|head tail IH] [|index] //= Bound; first by left.
 right. apply IH. exact Bound. Qed.
Lemma x0_cone_member st : List.In st OX_Q.x0_cone -> List.In st lo_module_0_stmts.
Proof.
 rewrite -x0_actual_slice. move=> Member.
 apply List.in_map_iff in Member. destruct Member as [index [Equal Member]]. subst st.
 apply nth_list_member. exact (OX_N.all_list_member _ _ _ _ x0_positions_bounded Member).
Qed.
Definition x0_pending_filter st := match st with
 | Sskip | Swire _ _ | Sreg _ => false
 | Sfcnct v _ | Sinvalid v => ~~ (v \in OX_C.reg_ids lo_module_0_stmts)
 | _ => true end.
Lemma x0_cone_ready_for_pending : all x0_pending_filter OX_Q.x0_cone = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.reg_ids.
Lemma x0_cone_pending st : List.In st OX_Q.x0_cone -> List.In st (OX_C.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold OX_C.pending. apply List.filter_In. split; first exact (x0_cone_member _ Member).
 exact (OX_N.all_list_member _ _ _ _ x0_cone_ready_for_pending Member).
Qed.
Lemma x0_now_type_node_member : List.In lo_module_0_stmt_24399 (OX_C.pending lo_module_0_stmts).
Proof.
 have Equal : nth (@Sskip VarOrder.T) lo_module_0_stmts 24399 = lo_module_0_stmt_24399.
 { vm_compute. reflexivity. }
 have Bound : 24399 < size lo_module_0_stmts. { vm_compute. reflexivity. }
 unfold OX_C.pending. apply List.filter_In. split; [rewrite -Equal; exact (nth_list_member _ _ _ _ Bound)|reflexivity].
Qed.
Lemma x0_fit_one word : OX_C.fit (Fuint 1) word = [::lsb word].
Proof.
 destruct word as [|bit tail]; first reflexivity.
 cbn [OX_C.fit sizeof_fgtyp].
 have Width : (1 - size (bit::tail) = 0)%nat.
 { change (1 - (size tail).+1 = 0)%nat. by rewrite subSS sub0n. }
 by rewrite Width zext0 take_cons take0.
Qed.
Lemma x0_enable_implies_commit choices phase state :
 OX_P.expr_true choices phase [::] (OX_F.PropertyEnable 77) lo_module_0_ports lo_module_0_stmts lo_assert_77_enable state ->
 OX_C.fit (Fuint 1) (Store.acc (8603%num) (OX_C.current_values state)) = [::true].
Proof.
 move=> [_ Value].
 rewrite (OX_F.invalid_free_value lo_assert_77_enable choices phase [::] (OX_F.PropertyEnable 77)
 (OX_C.current_values state) OX_T.canonical_types Logic.eq_refl) in Value.
 have Val := Some_inj Value. clear Value.
 unfold lo_assert_77_enable in Val.
 rewrite !value_binary in Val.
 cbn [OX_L.type_of_fexpr] in Val.
 rewrite OX_T.x0_canonical_commit_type OX_T.x0_canonical_guard_type in Val.
 change (OX_L.ebinop_op Band (Fuint 1) (Fuint 1)
 (OX_L.ebinop_op Band (Fuint 1) (Fuint 1)
 (OX_L.ebinop_op Band (Fuint 1) (Fuint 1) [::true]
 (Store.acc (8603%num) (OX_C.current_values state)))
 (Store.acc (8771%num) (OX_C.current_values state))) [::true] = [::true]) in Val.
 remember (Store.acc (8603%num) (OX_C.current_values state)) as commit.
 remember (Store.acc (8771%num) (OX_C.current_values state)) as guard.
 cbn [OX_L.ebinop_op] in Val.
 destruct commit as [|bit tail]; destruct guard as [|guardbit guardtail]; try discriminate Val.
 all: try (destruct bit); try (destruct guardbit); try discriminate Val.
 all: rewrite x0_fit_one; reflexivity.
Qed.
Lemma x0_predicate_abstract_type : OX_T.abstract_node_types (8770%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts.
Lemma x0_canonical_predicate_type : TE.vtyp (8770%num) OX_T.canonical_types = Fuint 1.
Proof.
 unfold OX_T.canonical_types. have Positive := OX_T.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite OX_T.complete_types_last.
 have Fact := OX_T.abstract_node_types_sound (8770%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (OX_C.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite x0_predicate_abstract_type in Fact. exact Fact.
Qed.
Lemma type_find_congruence identifier before after : TE.find identifier before = TE.find identifier after ->
 TE.vtyp identifier before = TE.vtyp identifier after.
Proof. unfold TE.vtyp. move=> Equal. by rewrite Equal. Qed.
Local Opaque lo_module_0_stmts OX_C.pending OX_C.reg_ids.
Local Opaque List.In OX_N.targets_disjoint_known OX_N.pending_targets.
Local Opaque LoVerification.LoVerification.complete_types OX_C.type_env TE.vtyp LoFirrtl.type_of_fexpr.
Theorem nutcore_evaluation_x0_value choices phase previous sample resetting states :
 OX_R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting = Some states ->
 exists state, OX_C.state_at [::] states = Some state /\
 (OX_C.fit (Fuint 1) (Store.acc (8603%num) (OX_C.current_values state)) = [::true] ->
 Store.acc (8770%num) (OX_C.current_values state) = [::true]).
Proof.
 move=> Run.
 have Valid : OX_C.valid_sample lo_module_0_ports sample = true.
 { eapply successful_eval_valid_sample; [exact x0_top_lookup|exact Run]. }
 pose proof (@targets_disjoint_valid_sample nut_pending lo_module_0_ports sample (NSC.reg_ids lo_module_0_stmts)) as Transport.
 specialize (Transport x0_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known).
 rename Transport into Disjoint.
 have [state [Root Snapshot]] := OX_S.eval_module_settlement_snapshot choices phase 1
 [::lo_module_0] (0%num) [::] previous sample resetting states Run.
 destruct Snapshot as [actual_ports [actual_statements [initial_store [initial_regs
 [final_types [final_known [children [Actual [Initialize Settle]]]]]]]]].
 rewrite x0_top_lookup in Actual.
 have ModuleEqual := Some_inj Actual.
 have PortsEqual := f_equal (fun m : OX_C.modul => match m with FInmod _ ps _ | FExmod _ ps _ => ps end) ModuleEqual.
 have StatementsEqual := f_equal (fun m : OX_C.modul => match m with FInmod _ _ ss | FExmod _ _ ss => ss end) ModuleEqual.
 cbn in PortsEqual,StatementsEqual. subst actual_ports actual_statements.
 have WireTypes identifier typ : List.In (identifier,typ) OX_T.x0_runtime_wires -> TE.vtyp identifier final_types = typ.
 { move=> Member.
   have Initial := OX_N.all_list_member _ _ _ _ OX_T.x0_runtime_initial_types Member.
   have Outside := OX_N.all_list_member _ _ _ _ OX_T.x0_runtime_outside_nodes Member.
   cbn [OX_T.wire_initial_check] in Initial. move/eqP: Initial => Initial.
   have Frame : TE.find identifier final_types = TE.find identifier (OX_C.type_env lo_module_0_ports lo_module_0_stmts).
   { eapply OX_X.x0_settle_type_frame; [exact Settle|exact Outside]. }
   have Converted := type_find_congruence identifier _ _ Frame.
   by rewrite Converted Initial. }
 have Nodes sink body : List.In (@Snode VarOrder.T sink body) (OX_C.pending lo_module_0_stmts) ->
 OX_N.final_node_equation choices phase [::] final_types (OX_C.current_values state) sink body.
 { move=> Member. eapply OX_N.successful_settle_node_equations; eassumption || exact nut_pending_targets_nodup. }
 have Connections sink body : List.In (@Sfcnct VarOrder.T sink body) (OX_C.pending lo_module_0_stmts) ->
 OX_X.final_connection_equation choices phase [::] final_types (OX_C.current_values state) sink body.
 { move=> Member. eapply OX_X.successful_settle_connection_equations; eassumption || exact nut_pending_targets_nodup. }
 have Cone : List.Forall (OX_Q.driver_equation choices phase [::] final_types (OX_C.current_values state)) OX_Q.x0_cone.
 { apply List.Forall_forall. move=> st Member. have Pending := x0_cone_pending _ Member.
   cbn [OX_Q.x0_cone] in Member.
   repeat destruct Member as [Equal|Member]; try contradiction; subst st;
   first [apply Nodes; exact Pending|apply Connections; exact Pending]. }
 have NowEquation := Nodes _ _ x0_now_type_node_member.
 have NowType : TE.vtyp (14783%num) final_types = Fuint 64.
 { have TypeEquation := proj1 NowEquation.
   change (TE.vtyp (14783%num) final_types = TE.vtyp (9764%num) final_types) in TypeEquation.
   rewrite TypeEquation. apply WireTypes. cbn [OX_T.x0_runtime_wires List.In]. tauto. }
 have Types : OX_Q.x0_wire_types final_types.
 { unfold OX_Q.x0_wire_types. repeat split; try exact NowType;
   apply WireTypes; cbn [OX_T.x0_runtime_wires List.In]; tauto. }
 exists state. split; [exact Root|]. move=> Commit.
 exact (OX_Q.x0_local_value choices phase [::] final_types (OX_C.current_values state) Cone Types Commit).
Qed.
Theorem nutcore_evaluation_x0_assertion choices phase previous sample resetting states :
 OX_R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting = Some states ->
 lo_assert_backend_wbu_checker_assert_20_77 choices phase states.
Proof.
 move=> Run. have [state [Root Value]] := nutcore_evaluation_x0_value choices phase previous sample resetting states Run.
 unfold lo_assert_backend_wbu_checker_assert_20_77.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 77 choices phase lo_assert_77_enable lo_assert_77_predicate states x0_top_lookup x0_instance_free)).
 rewrite Root. move=> Enable.
 have Commit := x0_enable_implies_commit choices phase state Enable.
 have Predicate := Value Commit.
 unfold OX_P.expr_true. split; first exact x0_canonical_predicate_type.
 change (Some (Store.acc (8770%num) (OX_C.current_values state)) = Some [::true]).
 by rewrite Predicate.
Qed.
Theorem nutcore_assert77 : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 lo_assert_backend_wbu_checker_assert_20_77 choices (OX_R.observation_phase inputs) (OX_C.final_state result).
Proof.
 move=> choices inputs result Run _.
 eapply (successful_run_observation choices (0%num) [::lo_module_0] inputs result
 (fun phase states => lo_assert_backend_wbu_checker_assert_20_77 choices phase states)); [|exact Run].
 move=> phase previous sample resetting states Evaluation.
 exact (nutcore_evaluation_x0_assertion choices phase previous sample resetting states Evaluation).
Qed.
Print Assumptions nutcore_evaluation_x0_value.
Print Assumptions nutcore_evaluation_x0_assertion.
Print Assumptions nutcore_assert77.
