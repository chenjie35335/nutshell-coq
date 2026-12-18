From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import LoRFRegisterFacts TLBRegisterProjection ValueFlowCertificates ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CSRRegister ActualEdgeSnapshot.
Module CSRPortIFUCacheStateRegister.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module L := LoRFRegisterFacts.LoRFRegisterFacts.
Import ActualFlatEdgeView ActualRegisterLane.
Definition body := @Emux VarOrder.T (@Eref VarOrder.T 157%num)
 (@Econst VarOrder.T (Fuint 3) (zeros 3)) (@Eref VarOrder.T 5590%num).
Lemma binding : CSRRegister.CSRRegister.binding lo_module_0_stmts
 5591%num 3 158%num 96869 97025 body.
Proof. vm_compute; repeat split; reflexivity. Qed.
Lemma declaration_split : lo_module_0_stmts = take 96869 lo_module_0_stmts ++
 @Sreg VarOrder.T (L.inactive_self_register 5591%num 3 158%num) :: drop 96870 lo_module_0_stmts.
Proof.
 have [At [Bound _]] := binding.
 rewrite {1}(L.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma drive_split : lo_module_0_stmts = take 97025 lo_module_0_stmts ++
 @Sfcnct VarOrder.T 5591%num body :: drop 97026 lo_module_0_stmts.
Proof.
 have [_ [_ [At [Bound _]]]] := binding.
 rewrite {1}(L.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 5591%num) nut_pending.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending.
Theorem next_value {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 TE.vtyp 5590%num (view_types view) = Fuint 3 ->
 Store.acc 5591%num (C.next_registers (view_state view)) =
 if is_zero (Store.acc 157%num (lane_store view))
 then C.fit (Fuint 3) (Store.acc 5590%num (lane_store view)) else zeros 3.
Proof.
 move=> Typ.
 have [_ [_ [_ [_ [Member [Before [After Tail]]]]]]] := binding.
 have [word [Value Saved]] := lane_driver_value view 5591%num 3 158%num
 (take 96869 lo_module_0_stmts) (drop 96870 lo_module_0_stmts)
 (take 97025 lo_module_0_stmts) (drop 97026 lo_module_0_stmts)
 body declaration_split drive_split Member Before After Tail.
 rewrite (F.invalid_free_value body choices phase [::] _ (lane_store view) (view_types view) Logic.eq_refl) in Value.
 unfold body in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal
 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn [LoFirrtl.type_of_fexpr] in Value. rewrite Typ in Value.
 case Reset:(is_zero (Store.acc 157%num (lane_store view))) in Value |- *;
 injection Value as Eq; rewrite Saved -Eq;
 try rewrite subnn zext0;
 try rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent;
 reflexivity.
Qed.
Theorem current_carry {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) old :
 C.state_at [::] previous = Some old ->
 Store.acc 5591%num (lane_store view) = Store.acc 5591%num (C.next_registers old).
Proof.
 move=> Root. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := binding.
 exact (lane_current_carry view 5591%num 3 158%num
 (take 96869 lo_module_0_stmts) (drop 96870 lo_module_0_stmts)
 old Root declaration_split After pending_frame).
Qed.
Theorem initialized choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc 5591%num (C.current_values st) = zeros 3 /\
 Store.acc 5591%num (C.next_registers st) = zeros 3.
Proof.
 move=> Init. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := binding.
 exact (TLBExecution.RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1
 [::lo_module_0] 0%num [::] [::] sample states lo_module_0_ports lo_module_0_stmts
 5591%num 3 158%num (take 96869 lo_module_0_stmts) (drop 96870 lo_module_0_stmts)
 nutcore_top_lookup declaration_split After pending_frame Init).
Qed.
Print Assumptions next_value.
Print Assumptions initialized.
End CSRPortIFUCacheStateRegister.
