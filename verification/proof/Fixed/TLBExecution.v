From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution.
From NutFixed Require LSU88Proof.
Module ActualFlatEdgeView.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.

Strategy -100 [nut_pending nut_initial_known].
Record edge_view choices phase previous inputs states : Type := {
 view_state : C.module_state;
 view_initial_store : Store.t;
 view_initial_regs : Store.t;
 view_types : TE.env;
 view_known : seq VarOrder.T;
 view_children : C.circuit_state;
 view_raw_regs : Store.t;
 view_root : C.state_at [::] states = Some view_state;
 view_initialize : R.initialize_regs choices phase [::] lo_module_0_stmts (C.state_at [::] previous)
 (LoFirrtl.upd_typenv_fports (filter C.is_input lo_module_0_ports) (TE.empty _))
 (C.input_store inputs) Store.empty = Some (view_initial_store,view_initial_regs);
 view_settle : R.settle choices phase [::] [::lo_module_0]
 (match C.state_at [::] previous with Some p => C.next_memories p | None => C.initial_memories lo_module_0_stmts end)
 (match C.state_at [::] previous with Some p => C.next_reads p | None => Store.empty end)
 (fun child child_path child_inputs => R.eval_module choices phase 0 [::lo_module_0] child child_path previous child_inputs false)
 (size (C.pending lo_module_0_stmts)) (C.pending lo_module_0_stmts)
 (map fst inputs ++ C.reg_ids lo_module_0_stmts) view_initial_store (C.type_env lo_module_0_ports lo_module_0_stmts) [::] =
 Some (C.current_values view_state,view_types,view_known,view_children);
 view_drives : R.register_drives choices phase [::] lo_module_0_stmts (C.reg_ids lo_module_0_stmts)
 view_known (C.current_values view_state) view_types view_initial_regs = Some view_raw_regs;
 view_fits : R.reset_and_fit choices phase [::] lo_module_0_stmts view_known (C.current_values view_state)
 view_types view_raw_regs = Some (C.next_registers view_state);
 view_nodes : forall sink body, List.In (@Snode VarOrder.T sink body) (C.pending lo_module_0_stmts) ->
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] view_types (C.current_values view_state) sink body;
 view_connections : forall sink body, List.In (@Sfcnct VarOrder.T sink body) (C.pending lo_module_0_stmts) ->
 NutProof.X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase [::] view_types (C.current_values view_state) sink body
}.
Local Opaque lo_module_0_stmts C.pending C.reg_ids.
Theorem successful_edge_view choices phase previous inputs states :
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false = Some states ->
 exists view : edge_view choices phase previous inputs states, True.
Proof.
 move=> Run.
 have [state [Root Snapshot]] := NutProof.LoRFRegisterFacts.LoRFRegisterFacts.eval_module_edge_snapshot choices phase 1 [::lo_module_0]
 (0%num) [::] previous inputs states Run.
 destruct Snapshot as [ports [statements [initial_store [initial_regs [types [known [children
 [raw_regs [Lookup [Initialize [Settle [Drives Fits]]]]]]]]]]]].
 rewrite nutcore_top_lookup in Lookup. have Equal := Some_inj Lookup.
 have PortsEqual := f_equal (fun m:C.modul => match m with FInmod _ ps _ | FExmod _ ps _ => ps end) Equal.
 have StmtsEqual := f_equal (fun m:C.modul => match m with FInmod _ _ ss | FExmod _ _ ss => ss end) Equal.
 cbn in PortsEqual,StmtsEqual. subst ports statements.
 have Valid : C.valid_sample lo_module_0_ports inputs = true.
 { eapply successful_eval_valid_sample; [exact nutcore_top_lookup|exact Run]. }
 have Disjoint := targets_disjoint_valid_sample _ _ _ _ nutcore_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known.
 have Nodes sink body : List.In (@Snode VarOrder.T sink body) (C.pending lo_module_0_stmts) ->
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] types (C.current_values state) sink body.
 { move=> Member. eapply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.successful_settle_node_equations; eassumption || exact nut_pending_targets_nodup. }
 have Connections sink body : List.In (@Sfcnct VarOrder.T sink body) (C.pending lo_module_0_stmts) ->
 NutProof.X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase [::] types (C.current_values state) sink body.
 { move=> Member. eapply NutProof.X0ConnectionEquations.X0ConnectionEquations.successful_settle_connection_equations; eassumption || exact nut_pending_targets_nodup. }
 eexists {| view_state := state; view_initial_store := initial_store; view_initial_regs := initial_regs;
 view_types := types; view_known := known; view_children := children; view_raw_regs := raw_regs;
 view_root := Root; view_initialize := Initialize; view_settle := Settle; view_drives := Drives;
 view_fits := Fits; view_nodes := Nodes; view_connections := Connections |}.
 exact I.
Qed.
Arguments view_state {choices phase previous inputs states} _.
Arguments view_initial_store {choices phase previous inputs states} _.
Arguments view_initial_regs {choices phase previous inputs states} _.
Arguments view_types {choices phase previous inputs states} _.
Arguments view_known {choices phase previous inputs states} _.
Arguments view_children {choices phase previous inputs states} _.
Arguments view_raw_regs {choices phase previous inputs states} _.
Arguments view_root {choices phase previous inputs states} _.
Arguments view_initialize {choices phase previous inputs states} _.
Arguments view_settle {choices phase previous inputs states} _.
Arguments view_drives {choices phase previous inputs states} _.
Arguments view_fits {choices phase previous inputs states} _.
Arguments view_nodes {choices phase previous inputs states} _ _ _ _.
Arguments view_connections {choices phase previous inputs states} _ _ _ _.

End ActualFlatEdgeView.

Module ActualRegisterLane.
Definition lane_store {choices phase previous inputs states} (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :=
 LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view).
Lemma node_frame_pending identifier ss :
 all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside identifier) ss = true ->
 all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside identifier) (LoCircuit.LoCircuit.pending ss) = true.
Proof. unfold LoCircuit.LoCircuit.pending. apply LSU88Proof.lsu_all_filter. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma lane_type_from_frame {choices phase previous inputs states} (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 TE.vtyp identifier (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) = typ ->
 all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside identifier) lo_module_0_stmts = true ->
 TE.vtyp identifier (ActualFlatEdgeView.view_types view) = typ.
Proof.
 move=> Initial Full.
 have Outside := node_frame_pending identifier lo_module_0_stmts Full.
 have Frame : TE.find identifier (ActualFlatEdgeView.view_types view) = TE.find identifier (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts).
 { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact (ActualFlatEdgeView.view_settle view)|exact Outside]. }
 have Typed := LSU88Proof.lsu_type_from_find _ _ _ Frame. exact (eq_trans Typed Initial).
Qed.
Lemma lane_reference_connection {choices phase previous inputs states} (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source width :
 List.In (@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp sink (ActualFlatEdgeView.view_types view) = Fuint width ->
 Store.acc sink (lane_store view) = LoCircuit.LoCircuit.fit (Fuint width) (Store.acc source (lane_store view)).
Proof.
 move=> Member Typ.
 have [word [Value Sink]] := ActualFlatEdgeView.view_connections view sink (@Eref VarOrder.T source) Member.
 change (Some (Store.acc source (lane_store view)) = Some word) in Value.
 have Word := Some_inj Value. rewrite -Word Typ in Sink. exact Sink.
Qed.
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
Lemma lane_current_carry {choices phase previous inputs states} (view:ActualFlatEdgeView.edge_view choices phase previous inputs states)
 identifier width clk decl_prefix decl_suffix old_state :
 LoCircuit.LoCircuit.state_at [::] previous = Some old_state ->
 lo_module_0_stmts = decl_prefix ++ @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register identifier width clk)::decl_suffix ->
 all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier) decl_suffix = true ->
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets identifier) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true ->
 Store.acc identifier (lane_store view) = Store.acc identifier (LoCircuit.LoCircuit.next_registers old_state).
Proof.
 move=> Previous Declaration After Outside.
 have Initialize := ActualFlatEdgeView.view_initialize view. rewrite Previous Declaration in Initialize.
 have [Initialized _] := LoRFInitializationFacts.LoRFInitializationFacts.initialize_inactive_self_held choices phase [::] decl_prefix decl_suffix old_state
 _ _ _ (ActualFlatEdgeView.view_initial_store view) (ActualFlatEdgeView.view_initial_regs view) identifier width clk After Initialize.
 have Frame : Store.acc identifier (lane_store view) = Store.acc identifier (ActualFlatEdgeView.view_initial_store view).
 { eapply LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame; [exact (ActualFlatEdgeView.view_settle view)|exact Outside]. }
 by rewrite Frame Initialized.
Qed.

End ActualRegisterLane.

Module RFInitializationBase.

(* This is the evaluator's initialization policy for lowered inactive-self
   declarations. It does not assert that the external reset input was high. *)
Lemma initialize_inactive_self_zero choices phase path prefix suffix types store regs final_store final_regs identifier width clk :
 all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier) suffix = true ->
 firrtl.LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase path
 (prefix ++ @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register identifier width clk)::suffix)
 None types store regs = Some (final_store,final_regs) ->
 Store.acc identifier final_store=nseq width false /\
 Store.acc identifier final_regs=nseq width false.
Proof.
 move=> After. rewrite NutProof.LoRFInitializationFacts.LoRFInitializationFacts.initialize_regs_app.
 case Prefix:(firrtl.LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase path prefix None types store regs)
 => [[middle_store middle_regs]|]; last discriminate.
 cbn [firrtl.LoFormalCircuit.LoFormalCircuit.initialize_regs NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register rid type clock reset firrtl.LoCircuit.LoCircuit.initialization_reset].
 rewrite eqxx. move=> Run.
 have [StoreFrame RegFrame]:=NutProof.LoRFInitializationFacts.LoRFInitializationFacts.initialize_regs_frame choices phase path suffix None types _ _ _ _ _ Run After.
 split; [rewrite StoreFrame|rewrite RegFrame]; apply Store.acc_upd_eq; exact (eqxx identifier).
Qed.

(* Initial settle can evaluate input-dependent combinational logic, but its
   pending statements do not overwrite the register lane. The resetting=true
   branch returns rs0 directly and does not run the ordinary edge drivers. *)
Lemma initial_evaluation_register_zero choices phase fuel modules mi path previous inputs states
 ports statements identifier width clk decl_prefix decl_suffix :
 firrtl.LoCircuit.LoCircuit.find_module mi modules=Some (@FInmod VarOrder.T mi ports statements) ->
 statements=decl_prefix ++ @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register identifier width clk)::decl_suffix ->
 all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier) decl_suffix=true ->
 all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets identifier) (firrtl.LoCircuit.LoCircuit.pending statements)=true ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase fuel modules mi path previous inputs true=Some states ->
 exists state,firrtl.LoCircuit.LoCircuit.state_at path states=Some state /\
 Store.acc identifier (firrtl.LoCircuit.LoCircuit.current_values state)=nseq width false /\
 Store.acc identifier (firrtl.LoCircuit.LoCircuit.next_registers state)=nseq width false.
Proof.
 move=> Lookup Declaration After Outside.
 destruct fuel as [|fuel]; first discriminate.
 cbn [firrtl.LoFormalCircuit.LoFormalCircuit.eval_module]. rewrite Lookup. move=> Run.
 case Guard:(all (fun p=>firrtl.LoCircuit.LoCircuit.explicit (firrtl.LoCircuit.LoCircuit.port_type p)) ports && all firrtl.LoCircuit.LoCircuit.supported statements &&
 uniq (map firrtl.LoCircuit.LoCircuit.port_id ports ++ flatten (map firrtl.LoCircuit.LoCircuit.declared statements)) &&
 uniq (flatten (map firrtl.LoCircuit.LoCircuit.drivers statements)) && firrtl.LoCircuit.LoCircuit.valid_sample ports inputs) in Run; last discriminate.
 case Init:(firrtl.LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase path statements None
 (LoFirrtl.upd_typenv_fports (filter firrtl.LoCircuit.LoCircuit.is_input ports) (TE.empty _))
 (firrtl.LoCircuit.LoCircuit.input_store inputs) Store.empty) => [[initial_store initial_regs]|] in Run; last discriminate.
 case Settled:(firrtl.LoFormalCircuit.LoFormalCircuit.settle choices phase path modules (firrtl.LoCircuit.LoCircuit.initial_memories statements) Store.empty
 (fun child child_path child_inputs=>firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase fuel modules child child_path previous child_inputs true)
 (size(firrtl.LoCircuit.LoCircuit.pending statements)) (firrtl.LoCircuit.LoCircuit.pending statements) (map fst inputs ++ firrtl.LoCircuit.LoCircuit.reg_ids statements)
 initial_store (firrtl.LoCircuit.LoCircuit.type_env ports statements) [::]) => [[[[values types] known] children]|] in Run; last discriminate.
 case Outputs:(firrtl.LoCircuit.LoCircuit.all_known (map firrtl.LoCircuit.LoCircuit.port_id (filter (fun q=>~~ firrtl.LoCircuit.LoCircuit.is_input q) ports)) known) in Run; last discriminate.
 move: Run => [<-].
 have InitCopy:=Init. rewrite Declaration in InitCopy.
 have [InitS InitR]:=initialize_inactive_self_zero choices phase path decl_prefix decl_suffix
 (LoFirrtl.upd_typenv_fports (filter firrtl.LoCircuit.LoCircuit.is_input ports) (TE.empty _))
 (firrtl.LoCircuit.LoCircuit.input_store inputs) Store.empty initial_store initial_regs identifier width clk After InitCopy.
 eexists; split; first by cbn; rewrite eqseqE eqxx.
 split; last exact InitR.
 have Frame:Store.acc identifier values=Store.acc identifier initial_store.
 { eapply firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame; [exact Settled|exact Outside]. }
 exact (eq_trans Frame InitS).

Qed.

End RFInitializationBase.

Import ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples.
Module ProtocolRun.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Definition initial_run choices inputs initial :=
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::]
 (head (C.zero_sample lo_module_0_ports) (samples inputs)) true = Some initial.
Definition execute choices initial xs states :=
 R.execute_samples choices 0 [::lo_module_0] 0%num xs initial = Some states.
(* The only inspected handshake belongs to the edge immediately preceding
   observation. On a singleton trace no response protocol is required. *)
Definition supported (response_ok : Store.t -> Prop) choices inputs :=
 forall initial prefix sample states state,
 initial_run choices inputs initial ->
 samples inputs = rcons prefix sample ->
 prefix <> [::] ->
 execute choices initial prefix states ->
 C.state_at [::] states = Some state ->
 response_ok (C.current_values state).
Lemma split_last choices initial prefix sample states :
 execute choices initial (rcons prefix sample) states ->
 exists previous,
 execute choices initial prefix previous /\
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] previous sample false = Some states.
Proof.
 unfold execute. rewrite -cats1 R.execute_samples_append.
 case Prefix:(R.execute_samples choices 0 [::lo_module_0] 0%num prefix initial)=>[previous|];last discriminate.
 rewrite add0n. cbn [R.execute_samples].
 case Eval:(R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] previous sample false)=>[after|];last discriminate.
 move=> [= <-]. exists previous. split; [reflexivity|exact Eval].
Qed.
Theorem final_safe choices inputs result (response_ok recorded safe : Store.t -> Prop)
 (Init : forall initial, initial_run choices inputs initial ->
   exists state, C.state_at [::] initial = Some state /\
   safe (C.current_values state) /\ recorded (C.next_registers state))
 (Capture : forall phase previous sample states (view : edge_view choices phase previous sample states),
   response_ok (lane_store view) -> recorded (C.next_registers (view_state view)))
 (Observe : forall phase previous sample states (view : edge_view choices phase previous sample states) old,
   C.state_at [::] previous = Some old -> recorded (C.next_registers old) -> safe (lane_store view)) :
 generated_lo_run choices inputs = Some result ->
 supported response_ok choices inputs ->
 exists state, C.state_at [::] (C.final_state result) = Some state /\ safe (C.current_values state).
Proof.
 move=> Run Protocol.
 have [initial [Initial Execute]] := successful_run_exact_samples choices 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts inputs result nutcore_top_lookup (ResetExecution.generated_run_original choices inputs result Run).
 have [first [First [Start Zero]]] := Init initial Initial.
 change (execute choices initial (samples inputs) (C.final_state result)) in Execute.
 have Parts (ss : seq C.sample) : ss = [::] \/ exists prefix sample, ss = rcons prefix sample.
 { case: ss /lastP => [|xs x]; [by left|right; by exists xs,x]. }
 destruct (Parts (samples inputs)) as [Empty|[prefix [sample Hist]]].
 - rewrite Empty in Execute.
   change (Some initial = Some (C.final_state result)) in Execute.
   exists first. rewrite <- (Some_inj Execute). exact (conj First Start).
 - rewrite Hist in Execute. have [prior [Before Last]] := split_last _ _ _ _ _ Execute.
   have [view _] := successful_edge_view _ _ _ _ _ Last.
   exists (view_state view). split; first exact (view_root view).
   destruct (Parts prefix) as [Nil|[xs [x Eq]]].
   + rewrite Nil in Before.
     change (Some initial = Some prior) in Before.
     apply (Observe _ _ _ _ view first); last exact Zero.
     by rewrite <- (Some_inj Before).
   + have Nonempty : prefix <> [::].
     { rewrite Eq -cats1. destruct xs; discriminate. }
     have Law := fun state => Protocol initial prefix sample prior state Initial Hist Nonempty Before.
     rewrite Eq in Before.
     have [prev [_ Penultimate]] := split_last _ _ _ _ _ Before.
     have [old _] := successful_edge_view _ _ _ _ _ Penultimate.
     apply (Observe _ _ _ _ view (view_state old) (view_root old)).
     exact (Capture _ _ _ _ old (Law _ (view_root old))).
Qed.
End ProtocolRun.
