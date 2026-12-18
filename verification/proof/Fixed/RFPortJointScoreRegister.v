From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import LoRFRegisterFacts TLBRegisterProjection ValueFlowCertificates ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CSRRegister ActualEdgeSnapshot.
Module RFJointScoreRegister.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module L := LoRFRegisterFacts.LoRFRegisterFacts.
Import ActualFlatEdgeView ActualRegisterLane.
Definition body := @Emux VarOrder.T (@Eref VarOrder.T 8544%num)
 (@Econst VarOrder.T (Fuint 32) (zeros 32)) (@Eref VarOrder.T 81182%num).
Lemma binding : CSRRegister.CSRRegister.binding lo_module_0_stmts
 81183%num 32 8545%num 16506 16924 body.
Proof. vm_compute; repeat split; reflexivity. Qed.
Lemma declaration_split : lo_module_0_stmts = take 16506 lo_module_0_stmts ++
 @Sreg VarOrder.T (L.inactive_self_register 81183%num 32 8545%num) :: drop 16507 lo_module_0_stmts.
Proof.
 have [At [Bound _]] := binding.
 rewrite {1}(L.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma drive_split : lo_module_0_stmts = take 16924 lo_module_0_stmts ++
 @Sfcnct VarOrder.T 81183%num body :: drop 16925 lo_module_0_stmts.
Proof.
 have [_ [_ [At [Bound _]]]] := binding.
 rewrite {1}(L.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 81183%num) nut_pending.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending.
Theorem next_value {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 TE.vtyp 81182%num (view_types view) = Fuint 32 ->
 Store.acc 81183%num (C.next_registers (view_state view)) =
 if is_zero (Store.acc 8544%num (lane_store view))
 then C.fit (Fuint 32) (Store.acc 81182%num (lane_store view)) else zeros 32.
Proof.
 move=> Typ.
 have [_ [_ [_ [_ [Member [Before [After Tail]]]]]]] := binding.
 have [word [Value Saved]] := lane_driver_value view 81183%num 32 8545%num
 (take 16506 lo_module_0_stmts) (drop 16507 lo_module_0_stmts)
 (take 16924 lo_module_0_stmts) (drop 16925 lo_module_0_stmts)
 body declaration_split drive_split Member Before After Tail.
 rewrite (F.invalid_free_value body choices phase [::] _ (lane_store view) (view_types view) Logic.eq_refl) in Value.
 unfold body in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal
 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn [LoFirrtl.type_of_fexpr] in Value. rewrite Typ in Value.
 case Reset:(is_zero (Store.acc 8544%num (lane_store view))) in Value |- *;
 injection Value as Eq; rewrite Saved -Eq;
 try rewrite subnn zext0;
 try rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent;
 reflexivity.
Qed.
Theorem current_carry {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) old :
 C.state_at [::] previous = Some old ->
 Store.acc 81183%num (lane_store view) = Store.acc 81183%num (C.next_registers old).
Proof.
 move=> Root. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := binding.
 exact (lane_current_carry view 81183%num 32 8545%num
 (take 16506 lo_module_0_stmts) (drop 16507 lo_module_0_stmts)
 old Root declaration_split After pending_frame).
Qed.
Theorem initialized choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc 81183%num (C.current_values st) = zeros 32 /\
 Store.acc 81183%num (C.next_registers st) = zeros 32.
Proof.
 move=> Init. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := binding.
 exact (TLBExecution.RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1
 [::lo_module_0] 0%num [::] [::] sample states lo_module_0_ports lo_module_0_stmts
 81183%num 32 8545%num (take 16506 lo_module_0_stmts) (drop 16507 lo_module_0_stmts)
 nutcore_top_lookup declaration_split After pending_frame Init).
Qed.
Print Assumptions next_value.
Print Assumptions initialized.
End RFJointScoreRegister.
