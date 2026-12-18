From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalSnapshots LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic DUTAdd64Cone DUTAdd64Evaluation.


(* Each checked declaration is in the new module's own type environment.
   No pending node can replace the type of any of the three ALU inputs. *)
Definition wire_initial_check (kv : VarOrder.T * fgtyp) :=
  TE.vtyp kv.1 (NSC.type_env lo_module_0_ports lo_module_0_stmts) == kv.2.
Lemma type_find_congruence identifier before after : TE.find identifier before = TE.find identifier after ->
 TE.vtyp identifier before = TE.vtyp identifier after.
Proof. unfold TE.vtyp. move=> Equal. by rewrite Equal. Qed.
Definition add64_runtime_wires : seq (VarOrder.T * fgtyp) :=
 [:: (76115%num,Fuint 7); (76117%num,Fuint 64); (76116%num,Fuint 64)].
Lemma add64_runtime_initial_types : all wire_initial_check add64_runtime_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma add64_runtime_outside_pending :
  all (fun kv => all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) nut_pending)
      add64_runtime_wires = true.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.

(* The three source connections are combinational drivers. *)
Definition add64_pending_filter st := match st with
 | Sskip | Swire _ _ | Sreg _ => false
 | Sfcnct v _ | Sinvalid v => ~~ (v \in NSC.reg_ids lo_module_0_stmts)
 | _ => true end.
Definition add64_connections : seq NSC.stmt :=
 [::lo_module_0_stmt_23467;lo_module_0_stmt_23468;lo_module_0_stmt_23469].
Definition add64_connection_positions : seq nat := [::23467;23468;23469].
Lemma add64_connection_slice :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) add64_connection_positions = add64_connections.
Proof. vm_compute. reflexivity. Qed.
Lemma add64_connection_bounds : all (fun i => i < size lo_module_0_stmts) add64_connection_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma add64_connection_filter : all add64_pending_filter add64_connections = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts NSC.reg_ids.
Lemma add64_connection_member st : List.In st add64_connections -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- add64_connection_slice. apply selected_nth_member. intros i Member.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ add64_connection_bounds Member).
Qed.
Lemma add64_connection_pending st : List.In st add64_connections -> List.In st (NSC.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold NSC.pending. apply List.filter_In. split; first exact (add64_connection_member _ Member).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ add64_connection_filter Member).
Qed.
Lemma add64_connection_width choices phase path types store sink body width :
 NutProof.X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase path types store sink body ->
 TE.vtyp sink types = Fuint width -> size (Store.acc sink store) = width.
Proof.
 move=> [word [_ Value]] Typ. rewrite Value Typ dut_fit_uint_low. exact (size_low _ _).
Qed.
Strategy -100 [nut_initial_known nut_pending].
Local Opaque lo_module_0_stmts NSC.pending NSC.reg_ids TE.vtyp.
Theorem add64_typed_evaluation choices phase previous sample resetting states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting = Some states ->
 exists state types, NSC.state_at [::] states = Some state /\
 dut_add64_driver_equations choices phase [::] types (NSC.current_values state) /\
 (forall identifier typ, List.In (identifier,typ) add64_runtime_wires -> TE.vtyp identifier types = typ) /\
 size (Store.acc (76117%num) (NSC.current_values state)) = 64%nat /\
 size (Store.acc (76116%num) (NSC.current_values state)) = 64%nat.
Proof.
 move=> Run.
 have Valid : NSC.valid_sample lo_module_0_ports sample = true.
 { eapply successful_eval_valid_sample; [exact nutcore_top_lookup|exact Run]. }
 pose proof (@targets_disjoint_valid_sample nut_pending lo_module_0_ports sample (NSC.reg_ids lo_module_0_stmts)) as Transport.
 specialize (Transport nutcore_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known).
 rename Transport into Disjoint.
 have [state [Root Snapshot]] := LoFormalSnapshots.LoFormalSnapshots.eval_module_settlement_snapshot choices phase 1
 [::lo_module_0] (0%num) [::] previous sample resetting states Run.
 destruct Snapshot as [actual_ports [actual_statements [initial_store [initial_regs
 [final_types [final_known [children [Actual [Initialize Settle]]]]]]]]].
 rewrite nutcore_top_lookup in Actual.
 have ModuleEqual := Some_inj Actual.
 have PortsEqual := f_equal (fun m : NSC.modul => match m with FInmod _ ps _ | FExmod _ ps _ => ps end) ModuleEqual.
 have StatementsEqual := f_equal (fun m : NSC.modul => match m with FInmod _ _ ss | FExmod _ _ ss => ss end) ModuleEqual.
 cbn in PortsEqual,StatementsEqual. subst actual_ports actual_statements.
 have WireTypes identifier typ : List.In (identifier,typ) add64_runtime_wires -> TE.vtyp identifier final_types = typ.
 { move=> Member.
   have Initial := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ add64_runtime_initial_types Member.
   have Outside := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ add64_runtime_outside_pending Member.
   cbn [wire_initial_check] in Initial. move/eqP: Initial => Initial.
   have Frame : TE.find identifier final_types = TE.find identifier (NSC.type_env lo_module_0_ports lo_module_0_stmts).
   { eapply NutProof.X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact Settle|exact Outside]. }
   have Converted := type_find_congruence identifier _ _ Frame.
   by rewrite Converted Initial. }
 have Nodes sink body : List.In (@Snode VarOrder.T sink body) (NSC.pending lo_module_0_stmts) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] final_types (NSC.current_values state) sink body.
 { move=> Member. eapply LoFormalNodeEquations.LoFormalNodeEquations.successful_settle_node_equations; eassumption || exact nut_pending_targets_nodup. }
 have Connections sink body : List.In (@Sfcnct VarOrder.T sink body) (NSC.pending lo_module_0_stmts) ->
 NutProof.X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase [::] final_types (NSC.current_values state) sink body.
 { move=> Member. eapply NutProof.X0ConnectionEquations.X0ConnectionEquations.successful_settle_connection_equations; eassumption || exact nut_pending_targets_nodup. }
 exists state,final_types. split; first exact Root.
 split.
 -
 unfold dut_add64_driver_equations. apply List.Forall_forall.
 move=> statement Member. have [sink [body Equal]] := add64_member_node statement Member.
 subst statement. change (LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] final_types (NSC.current_values state) sink body).
 apply Nodes. apply snode_is_pending. exact (add64_member_actual _ Member).
 - split; first exact WireTypes.
   split.
   + eapply add64_connection_width with (body := @Eref VarOrder.T (75913%num)).
     * apply Connections. apply add64_connection_pending. cbn [add64_connections List.In]. tauto.
     * apply WireTypes. cbn [add64_runtime_wires List.In]. tauto.
   + eapply add64_connection_width with (body := @Eref VarOrder.T (75911%num)).
     * apply Connections. apply add64_connection_pending. cbn [add64_connections List.In]. tauto.
     * apply WireTypes. cbn [add64_runtime_wires List.In]. tauto.
Qed.

(* This is the selected ALU adder, before the result mux and writeback.
   The data and their widths come from the successful module evaluation. *)
Theorem add64_actual_sum choices phase previous sample resetting states :
  LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::]
    previous sample resetting = Some states ->
  exists state, NSC.state_at [::] states = Some state /\
    let s := NSC.current_values state in
    Store.acc (76115%num) s = from_nat 7 64 ->
    to_Zpos (low 64 (Store.acc (81006%num) s)) =
      ((to_Zpos (Store.acc (76117%num) s) +
        to_Zpos (Store.acc (76116%num) s)) mod 2 ^ 64)%Z.
Proof.
  move=> Run.
  have [state [types [Root [Drivers [Types [Left Right]]]]]] :=
    add64_typed_evaluation choices phase previous sample resetting states Run.
  exists state. split; first exact Root.
  move=> s Selected.
  have FunctionType : TE.vtyp (76115%num) types = Fuint 7 by apply Types; left.
  have LeftType : TE.vtyp (76117%num) types = Fuint 64 by apply Types; right; left.
  have RightType : TE.vtyp (76116%num) types = Fuint 64 by apply Types; right; right; left.
  have [_ [_ Sum]] := dut_add64_adder_contract choices phase [::] types
    (NSC.current_values state) _ _ Drivers FunctionType LeftType RightType
    Selected (Logic.eq_refl _) (Logic.eq_refl _) Left Right.
  exact Sum.
Qed.
