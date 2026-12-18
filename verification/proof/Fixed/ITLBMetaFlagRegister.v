From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import LoRFRegisterFacts TLBRegisterProjection ValueFlowCertificates ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CSRRegister ActualEdgeSnapshot.
Module ITLBMetaFlagRegister.
Import ActualFlatEdgeView ActualRegisterLane.
Definition body := @Eref VarOrder.T 5954%num.
Lemma binding : CSRRegister.CSRRegister.binding lo_module_0_stmts
 5955%num 8 5767%num 95900 96519 body.
Proof. vm_compute; repeat split; reflexivity. Qed.
Lemma declaration_split : lo_module_0_stmts = take 95900 lo_module_0_stmts ++
 @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register 5955%num 8 5767%num) :: drop 95901 lo_module_0_stmts.
Proof.
 have [At [Bound _]] := binding.
 rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma drive_split : lo_module_0_stmts = take 96519 lo_module_0_stmts ++
 @Sfcnct VarOrder.T 5955%num body :: drop 96520 lo_module_0_stmts.
Proof.
 have [_ [_ [At [Bound _]]]] := binding.
 rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 5955%num) nut_pending.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.pending.
Theorem next_value {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 TE.vtyp 5954%num (view_types view) = Fuint 8 ->
 Store.acc 5955%num (LoCircuit.LoCircuit.next_registers (view_state view)) =
 LoCircuit.LoCircuit.fit (Fuint 8) (Store.acc 5954%num (lane_store view)).
Proof.
 move=> Typ.
 have [_ [_ [_ [_ [Member [Before [After Tail]]]]]]] := binding.
 have [word [Value Saved]] := lane_driver_value view 5955%num 8 5767%num
 (take 95900 lo_module_0_stmts) (drop 95901 lo_module_0_stmts)
 (take 96519 lo_module_0_stmts) (drop 96520 lo_module_0_stmts)
 body declaration_split drive_split Member Before After Tail.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value body choices phase [::] _ (lane_store view) (view_types view) Logic.eq_refl) in Value.
 unfold body in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 injection Value as Eq. rewrite Saved -Eq.
 reflexivity.
Qed.
Theorem current_carry {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) old :
 LoCircuit.LoCircuit.state_at [::] previous = Some old ->
 Store.acc 5955%num (lane_store view) = Store.acc 5955%num (LoCircuit.LoCircuit.next_registers old).
Proof.
 move=> Root. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := binding.
 exact (lane_current_carry view 5955%num 8 5767%num
 (take 95900 lo_module_0_stmts) (drop 95901 lo_module_0_stmts)
 old Root declaration_split After pending_frame).
Qed.
Theorem initialized choices sample states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] sample true = Some states ->
 exists st, LoCircuit.LoCircuit.state_at [::] states = Some st /\
 Store.acc 5955%num (LoCircuit.LoCircuit.current_values st) = zeros 8 /\
 Store.acc 5955%num (LoCircuit.LoCircuit.next_registers st) = zeros 8.
Proof.
 move=> Init. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := binding.
 exact (TLBExecution.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1
 [::lo_module_0] 0%num [::] [::] sample states lo_module_0_ports lo_module_0_stmts
 5955%num 8 5767%num (take 95900 lo_module_0_stmts) (drop 95901 lo_module_0_stmts)
 nutcore_top_lookup declaration_split After pending_frame Init).
Qed.
Print Assumptions next_value.
Print Assumptions initialized.
End ITLBMetaFlagRegister.
