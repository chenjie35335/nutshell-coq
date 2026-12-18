From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import LoRFRegisterFacts TLBRegisterProjection ValueFlowCertificates ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CSRRegister ActualEdgeSnapshot.
Module ITLBMetaEnableRegister.
Import ActualFlatEdgeView ActualRegisterLane.
Definition body := @Emux VarOrder.T (@Eref VarOrder.T 5766%num)
 (@Econst VarOrder.T (Fuint 1) (zeros 1)) (@Eref VarOrder.T 5966%num).
Lemma binding : CSRRegister.CSRRegister.binding lo_module_0_stmts
 5967%num 1 5767%num 95882 96513 body.
Proof. vm_compute; repeat split; reflexivity. Qed.
Lemma declaration_split : lo_module_0_stmts = take 95882 lo_module_0_stmts ++
 @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register 5967%num 1 5767%num) :: drop 95883 lo_module_0_stmts.
Proof.
 have [At [Bound _]] := binding.
 rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma drive_split : lo_module_0_stmts = take 96513 lo_module_0_stmts ++
 @Sfcnct VarOrder.T 5967%num body :: drop 96514 lo_module_0_stmts.
Proof.
 have [_ [_ [At [Bound _]]]] := binding.
 rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 5967%num) nut_pending.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.pending.
Theorem next_value {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 TE.vtyp 5966%num (view_types view) = Fuint 1 ->
 Store.acc 5967%num (LoCircuit.LoCircuit.next_registers (view_state view)) =
 if is_zero (Store.acc 5766%num (lane_store view))
 then LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc 5966%num (lane_store view)) else zeros 1.
Proof.
 move=> Typ.
 have [_ [_ [_ [_ [Member [Before [After Tail]]]]]]] := binding.
 have [word [Value Saved]] := lane_driver_value view 5967%num 1 5767%num
 (take 95882 lo_module_0_stmts) (drop 95883 lo_module_0_stmts)
 (take 96513 lo_module_0_stmts) (drop 96514 lo_module_0_stmts)
 body declaration_split drive_split Member Before After Tail.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value body choices phase [::] _ (lane_store view) (view_types view) Logic.eq_refl) in Value.
 unfold body in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal
 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn [LoFirrtl.type_of_fexpr] in Value. rewrite Typ in Value.
 case Reset:(is_zero (Store.acc 5766%num (lane_store view))) in Value |- *;
 injection Value as Eq; rewrite Saved -Eq;
 try rewrite subnn zext0;
 try rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent;
 reflexivity.
Qed.
Theorem current_carry {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) old :
 LoCircuit.LoCircuit.state_at [::] previous = Some old ->
 Store.acc 5967%num (lane_store view) = Store.acc 5967%num (LoCircuit.LoCircuit.next_registers old).
Proof.
 move=> Root. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := binding.
 exact (lane_current_carry view 5967%num 1 5767%num
 (take 95882 lo_module_0_stmts) (drop 95883 lo_module_0_stmts)
 old Root declaration_split After pending_frame).
Qed.
Theorem initialized choices sample states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] sample true = Some states ->
 exists st, LoCircuit.LoCircuit.state_at [::] states = Some st /\
 Store.acc 5967%num (LoCircuit.LoCircuit.current_values st) = zeros 1 /\
 Store.acc 5967%num (LoCircuit.LoCircuit.next_registers st) = zeros 1.
Proof.
 move=> Init. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := binding.
 exact (TLBExecution.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1
 [::lo_module_0] 0%num [::] [::] sample states lo_module_0_ports lo_module_0_stmts
 5967%num 1 5767%num (take 95882 lo_module_0_stmts) (drop 95883 lo_module_0_stmts)
 nutcore_top_lookup declaration_split After pending_frame Init).
Qed.
Print Assumptions next_value.
Print Assumptions initialized.
End ITLBMetaEnableRegister.
