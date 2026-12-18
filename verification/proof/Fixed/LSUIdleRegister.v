From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import LoRFRegisterFacts TLBRegisterProjection ValueFlowCertificates ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CSRRegister ActualEdgeSnapshot.
Module LSUIdleRegister.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module L := LoRFRegisterFacts.LoRFRegisterFacts.
Import ActualFlatEdgeView ActualRegisterLane.
Definition body := @Emux VarOrder.T (@Eref VarOrder.T 76072%num)
 (@Econst VarOrder.T (Fuint 3) (zeros 3)) (@Eref VarOrder.T 80152%num).
Lemma binding : CSRRegister.CSRRegister.binding lo_module_0_stmts
 80153%num 3 76073%num 18329 18567 body.
Proof. vm_compute; repeat split; reflexivity. Qed.
Lemma declaration_split : lo_module_0_stmts = take 18329 lo_module_0_stmts ++
 @Sreg VarOrder.T (L.inactive_self_register 80153%num 3 76073%num) :: drop 18330 lo_module_0_stmts.
Proof.
 have [At [Bound _]] := binding.
 rewrite {1}(L.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma drive_split : lo_module_0_stmts = take 18567 lo_module_0_stmts ++
 @Sfcnct VarOrder.T 80153%num body :: drop 18568 lo_module_0_stmts.
Proof.
 have [_ [_ [At [Bound _]]]] := binding.
 rewrite {1}(L.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 80153%num) nut_pending.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending.
Lemma body_zero te store : TE.vtyp 80152%num te = Fuint 3 -> Store.acc 80152%num store = zeros 3 ->
 C.value body store te = zeros 3.
Proof.
 move=> Typ Word. unfold body.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal
 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
 cbn [LoFirrtl.type_of_fexpr]. rewrite Typ Word.
 case: (is_zero (Store.acc 76072%num store)); reflexivity.
Qed.
Theorem next_zero {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 TE.vtyp 80152%num (view_types view) = Fuint 3 ->
 Store.acc 80152%num (lane_store view) = zeros 3 ->
 Store.acc 80153%num (C.next_registers (view_state view)) = zeros 3.
Proof.
 move=> Typ Word.
 have [_ [_ [_ [_ [Member [Before [After Tail]]]]]]] := binding.
 have [word [Value Saved]] := lane_driver_value view 80153%num 3 76073%num
 (take 18329 lo_module_0_stmts) (drop 18330 lo_module_0_stmts)
 (take 18567 lo_module_0_stmts) (drop 18568 lo_module_0_stmts)
 body declaration_split drive_split Member Before After Tail.
 rewrite (F.invalid_free_value body choices phase [::] _ (lane_store view) (view_types view) Logic.eq_refl)
 (body_zero _ _ Typ Word) in Value.
 injection Value as Eq. rewrite Saved -Eq. reflexivity.
Qed.
Theorem current_carry {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) old :
 C.state_at [::] previous = Some old ->
 Store.acc 80153%num (lane_store view) = Store.acc 80153%num (C.next_registers old).
Proof.
 move=> Root. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := binding.
 exact (lane_current_carry view 80153%num 3 76073%num
 (take 18329 lo_module_0_stmts) (drop 18330 lo_module_0_stmts)
 old Root declaration_split After pending_frame).
Qed.
Theorem initialized choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc 80153%num (C.current_values st) = zeros 3 /\
 Store.acc 80153%num (C.next_registers st) = zeros 3.
Proof.
 move=> Init. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := binding.
 exact (TLBExecution.RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1
 [::lo_module_0] 0%num [::] [::] sample states lo_module_0_ports lo_module_0_stmts
 80153%num 3 76073%num (take 18329 lo_module_0_stmts) (drop 18330 lo_module_0_stmts)
 nutcore_top_lookup declaration_split After pending_frame Init).
Qed.
Print Assumptions next_zero.
Print Assumptions initialized.
End LSUIdleRegister.
