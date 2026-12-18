From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoVerification LoFormalExpr LoFormalVerification LoFormalCircuit
  LoFormalNodeEquations LoFormalSnapshots.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoRunObservation LoRootInstances LoExpressionFacts.
From NutFixed Require Import UpdatedStatic ResetExecution.

From NutProof Require Import TypeFlowCertificates TypeFlowCheckedFieldsSound.
From NutProof Require X0ConnectionEquations DecoderMaskProjection UIntComparisonZero.
From NutFixed Require Import ALU89Proof DUTAdd64Cone.

From NutFixed Require Import IBF91Cone.

From NutFixed Require Import IBF91Observation.
From NutFixed Require LSU88Proof.
Strategy -100 [nut_initial_known nut_pending].

Lemma type_frame id :
  all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside id) lo_module_0_stmts ->
  all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside id) nut_pending.
Proof.
  move=> Outside. unfold nut_pending, NSC.pending. apply LSU88Proof.lsu_all_filter. exact Outside.
Qed.

Local Opaque lo_module_0_stmts NSC.pending NSC.reg_ids NSC.type_env TE.vtyp.
Local Opaque TypeFlowCheckedFieldsSound.check_fields propagate_node_types.
Strategy -100 [checked_fields].
Theorem evaluation_protocol_iff choices phase previous sample resetting states :
  LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::]
    previous sample resetting = Some states ->
  (lo_assert_frontend_ibf_assert_91 choices phase states <-> observation_protocol states).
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
 have Front : frontier_type_facts final_types frontier.
 { apply List.Forall_forall. move=> [id typ] Member.
   have Initial := TFN.all_list_member _ _ _ _ initial_frontier Member.
   have Outside := TFN.all_list_member _ _ _ _ frame_frontier Member.
   have Frame : TE.find id final_types = TE.find id (NSC.type_env lo_module_0_ports lo_module_0_stmts).
   { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame;
       [exact Settle | exact (type_frame id Outside)]. }
   change (TE.vtyp id final_types = typ).
   rewrite (LSU88Proof.lsu_type_from_find _ _ _ Frame). move/eqP: Initial => Init. exact Init. }
 have Nodes sink body : List.In (@Snode VarOrder.T sink body) type_nodes ->
    TFN.final_node_equation choices phase [::] final_types (NSC.current_values state) sink body.
 { move=> Member. eapply TFN.successful_settle_node_equations;
     [exact Settle|exact nut_pending_targets_nodup|exact Disjoint|].
   apply snode_is_pending. exact (cone_member _ Member). }
 have Equations : List.Forall (type_node_equation final_types) type_nodes.
 { apply List.Forall_forall. move=> st Member.
   have [sink [body Equal]] := is_node st Member. subst st.
   exact (proj1 (Nodes sink body Member)). }
 have Types := TypeFlowCheckedFieldsSound.sound frontier type_nodes fields final_types
   Front Equations canonical_fields.
 have [_ [Pred En]] := actual_control_values choices phase final_types (NSC.current_values state) Types Nodes.
 have Iff := actual_protocol_iff choices phase final_types (NSC.current_values state) Types Nodes.
 rewrite Pred En in Iff.
 have Check := rooted_iff choices phase states state _ _ Root Pred En.
 split.
 - move=> H actual Equal. rewrite Root in Equal. have Same := Some_inj Equal. subst actual.
   exact (proj2 Iff (proj1 Check H)).
 - move=> H. exact (proj2 Check (proj1 Iff (H _ Root))).
Qed.

Theorem generated_ibf91_iff choices inputs result :
  generated_lo_run choices inputs = Some result ->
  (lo_assert_frontend_ibf_assert_91 choices (LoFormalCircuit.observation_phase inputs)
     (NSC.final_state result) <-> observation_protocol (NSC.final_state result)).
Proof.
  move=> Run.
  apply (successful_run_observation choices (0%num) [::lo_module_0] inputs result
    (fun phase states => lo_assert_frontend_ibf_assert_91 choices phase states <->
      observation_protocol states)).
  - exact (evaluation_protocol_iff choices).
  - exact (ResetExecution.generated_run_original choices inputs result Run).
Qed.

Theorem generated_ibf91_conditional choices inputs result :
  generated_lo_run choices inputs = Some result ->
  observation_protocol (NSC.final_state result) ->
  lo_assert_frontend_ibf_assert_91 choices (LoFormalCircuit.observation_phase inputs)
    (NSC.final_state result).
Proof. move=> Run. exact (proj2 (generated_ibf91_iff choices inputs result Run)). Qed.
Print Assumptions generated_ibf91_iff.
