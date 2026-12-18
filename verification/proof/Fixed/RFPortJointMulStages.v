From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import LoRFRegisterFacts TLBRegisterProjection ValueFlowCertificates ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CSRRegister ActualEdgeSnapshot.
Module RFJointMulStages.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module L := LoRFRegisterFacts.LoRFRegisterFacts.
Import ActualFlatEdgeView ActualRegisterLane.
Module Launch.
Definition body := @Eref VarOrder.T 80109%num.
Lemma binding : CSRRegister.CSRRegister.binding lo_module_0_stmts
 80108%num 1 79619%num 18614 18632 body.
Proof. vm_compute; repeat split; reflexivity. Qed.
Lemma declaration_split : lo_module_0_stmts = take 18614 lo_module_0_stmts ++
 @Sreg VarOrder.T (L.inactive_self_register 80108%num 1 79619%num) :: drop 18615 lo_module_0_stmts.
Proof.
 have [At [Bound _]] := binding.
 rewrite {1}(L.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma drive_split : lo_module_0_stmts = take 18632 lo_module_0_stmts ++
 @Sfcnct VarOrder.T 80108%num body :: drop 18633 lo_module_0_stmts.
Proof.
 have [_ [_ [At [Bound _]]]] := binding.
 rewrite {1}(L.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 80108%num) nut_pending.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending.
Theorem next_value {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 Store.acc 80108%num (C.next_registers (view_state view)) =
 C.fit (Fuint 1) (Store.acc 80109%num (lane_store view)).
Proof.
 have [_ [_ [_ [_ [Member [Before [After Tail]]]]]]] := binding.
 have [word [Value Saved]] := lane_driver_value view 80108%num 1 79619%num
 (take 18614 lo_module_0_stmts) (drop 18615 lo_module_0_stmts)
 (take 18632 lo_module_0_stmts) (drop 18633 lo_module_0_stmts)
 body declaration_split drive_split Member Before After Tail.
 change (Some (Store.acc 80109%num (lane_store view))=Some word) in Value.
 injection Value as Eq. by rewrite Saved -Eq.
Qed.
Theorem current_carry {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) old :
 C.state_at [::] previous = Some old ->
 Store.acc 80108%num (lane_store view) = Store.acc 80108%num (C.next_registers old).
Proof.
 move=> Root. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := binding.
 exact (lane_current_carry view 80108%num 1 79619%num
 (take 18614 lo_module_0_stmts) (drop 18615 lo_module_0_stmts)
 old Root declaration_split After pending_frame).
Qed.
Theorem initialized choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc 80108%num (C.current_values st) = zeros 1 /\
 Store.acc 80108%num (C.next_registers st) = zeros 1.
Proof.
 move=> Init. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := binding.
 exact (TLBExecution.RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1
 [::lo_module_0] 0%num [::] [::] sample states lo_module_0_ports lo_module_0_stmts
 80108%num 1 79619%num (take 18614 lo_module_0_stmts) (drop 18615 lo_module_0_stmts)
 nutcore_top_lookup declaration_split After pending_frame Init).
Qed.
End Launch.
Module First.
Definition body := @Eref VarOrder.T 80108%num.
Lemma binding : CSRRegister.CSRRegister.binding lo_module_0_stmts
 80107%num 1 79619%num 18615 18633 body.
Proof. vm_compute; repeat split; reflexivity. Qed.
Lemma declaration_split : lo_module_0_stmts = take 18615 lo_module_0_stmts ++
 @Sreg VarOrder.T (L.inactive_self_register 80107%num 1 79619%num) :: drop 18616 lo_module_0_stmts.
Proof.
 have [At [Bound _]] := binding.
 rewrite {1}(L.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma drive_split : lo_module_0_stmts = take 18633 lo_module_0_stmts ++
 @Sfcnct VarOrder.T 80107%num body :: drop 18634 lo_module_0_stmts.
Proof.
 have [_ [_ [At [Bound _]]]] := binding.
 rewrite {1}(L.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 80107%num) nut_pending.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending.
Theorem next_value {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 Store.acc 80107%num (C.next_registers (view_state view)) =
 C.fit (Fuint 1) (Store.acc 80108%num (lane_store view)).
Proof.
 have [_ [_ [_ [_ [Member [Before [After Tail]]]]]]] := binding.
 have [word [Value Saved]] := lane_driver_value view 80107%num 1 79619%num
 (take 18615 lo_module_0_stmts) (drop 18616 lo_module_0_stmts)
 (take 18633 lo_module_0_stmts) (drop 18634 lo_module_0_stmts)
 body declaration_split drive_split Member Before After Tail.
 change (Some (Store.acc 80108%num (lane_store view))=Some word) in Value.
 injection Value as Eq. by rewrite Saved -Eq.
Qed.
Theorem current_carry {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) old :
 C.state_at [::] previous = Some old ->
 Store.acc 80107%num (lane_store view) = Store.acc 80107%num (C.next_registers old).
Proof.
 move=> Root. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := binding.
 exact (lane_current_carry view 80107%num 1 79619%num
 (take 18615 lo_module_0_stmts) (drop 18616 lo_module_0_stmts)
 old Root declaration_split After pending_frame).
Qed.
Theorem initialized choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc 80107%num (C.current_values st) = zeros 1 /\
 Store.acc 80107%num (C.next_registers st) = zeros 1.
Proof.
 move=> Init. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := binding.
 exact (TLBExecution.RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1
 [::lo_module_0] 0%num [::] [::] sample states lo_module_0_ports lo_module_0_stmts
 80107%num 1 79619%num (take 18615 lo_module_0_stmts) (drop 18616 lo_module_0_stmts)
 nutcore_top_lookup declaration_split After pending_frame Init).
Qed.
End First.
Module Second.
Definition body := @Eref VarOrder.T 80107%num.
Lemma binding : CSRRegister.CSRRegister.binding lo_module_0_stmts
 80105%num 1 79619%num 18616 18634 body.
Proof. vm_compute; repeat split; reflexivity. Qed.
Lemma declaration_split : lo_module_0_stmts = take 18616 lo_module_0_stmts ++
 @Sreg VarOrder.T (L.inactive_self_register 80105%num 1 79619%num) :: drop 18617 lo_module_0_stmts.
Proof.
 have [At [Bound _]] := binding.
 rewrite {1}(L.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma drive_split : lo_module_0_stmts = take 18634 lo_module_0_stmts ++
 @Sfcnct VarOrder.T 80105%num body :: drop 18635 lo_module_0_stmts.
Proof.
 have [_ [_ [At [Bound _]]]] := binding.
 rewrite {1}(L.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 80105%num) nut_pending.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending.
Theorem next_value {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 Store.acc 80105%num (C.next_registers (view_state view)) =
 C.fit (Fuint 1) (Store.acc 80107%num (lane_store view)).
Proof.
 have [_ [_ [_ [_ [Member [Before [After Tail]]]]]]] := binding.
 have [word [Value Saved]] := lane_driver_value view 80105%num 1 79619%num
 (take 18616 lo_module_0_stmts) (drop 18617 lo_module_0_stmts)
 (take 18634 lo_module_0_stmts) (drop 18635 lo_module_0_stmts)
 body declaration_split drive_split Member Before After Tail.
 change (Some (Store.acc 80107%num (lane_store view))=Some word) in Value.
 injection Value as Eq. by rewrite Saved -Eq.
Qed.
Theorem current_carry {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) old :
 C.state_at [::] previous = Some old ->
 Store.acc 80105%num (lane_store view) = Store.acc 80105%num (C.next_registers old).
Proof.
 move=> Root. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := binding.
 exact (lane_current_carry view 80105%num 1 79619%num
 (take 18616 lo_module_0_stmts) (drop 18617 lo_module_0_stmts)
 old Root declaration_split After pending_frame).
Qed.
Theorem initialized choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc 80105%num (C.current_values st) = zeros 1 /\
 Store.acc 80105%num (C.next_registers st) = zeros 1.
Proof.
 move=> Init. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := binding.
 exact (TLBExecution.RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1
 [::lo_module_0] 0%num [::] [::] sample states lo_module_0_ports lo_module_0_stmts
 80105%num 1 79619%num (take 18616 lo_module_0_stmts) (drop 18617 lo_module_0_stmts)
 nutcore_top_lookup declaration_split After pending_frame Init).
Qed.
End Second.
Module Third.
Definition body := @Eref VarOrder.T 80105%num.
Lemma binding : CSRRegister.CSRRegister.binding lo_module_0_stmts
 80106%num 1 79619%num 18617 18635 body.
Proof. vm_compute; repeat split; reflexivity. Qed.
Lemma declaration_split : lo_module_0_stmts = take 18617 lo_module_0_stmts ++
 @Sreg VarOrder.T (L.inactive_self_register 80106%num 1 79619%num) :: drop 18618 lo_module_0_stmts.
Proof.
 have [At [Bound _]] := binding.
 rewrite {1}(L.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma drive_split : lo_module_0_stmts = take 18635 lo_module_0_stmts ++
 @Sfcnct VarOrder.T 80106%num body :: drop 18636 lo_module_0_stmts.
Proof.
 have [_ [_ [At [Bound _]]]] := binding.
 rewrite {1}(L.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 80106%num) nut_pending.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending.
Theorem next_value {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 Store.acc 80106%num (C.next_registers (view_state view)) =
 C.fit (Fuint 1) (Store.acc 80105%num (lane_store view)).
Proof.
 have [_ [_ [_ [_ [Member [Before [After Tail]]]]]]] := binding.
 have [word [Value Saved]] := lane_driver_value view 80106%num 1 79619%num
 (take 18617 lo_module_0_stmts) (drop 18618 lo_module_0_stmts)
 (take 18635 lo_module_0_stmts) (drop 18636 lo_module_0_stmts)
 body declaration_split drive_split Member Before After Tail.
 change (Some (Store.acc 80105%num (lane_store view))=Some word) in Value.
 injection Value as Eq. by rewrite Saved -Eq.
Qed.
Theorem current_carry {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) old :
 C.state_at [::] previous = Some old ->
 Store.acc 80106%num (lane_store view) = Store.acc 80106%num (C.next_registers old).
Proof.
 move=> Root. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := binding.
 exact (lane_current_carry view 80106%num 1 79619%num
 (take 18617 lo_module_0_stmts) (drop 18618 lo_module_0_stmts)
 old Root declaration_split After pending_frame).
Qed.
Theorem initialized choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc 80106%num (C.current_values st) = zeros 1 /\
 Store.acc 80106%num (C.next_registers st) = zeros 1.
Proof.
 move=> Init. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := binding.
 exact (TLBExecution.RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1
 [::lo_module_0] 0%num [::] [::] sample states lo_module_0_ports lo_module_0_stmts
 80106%num 1 79619%num (take 18617 lo_module_0_stmts) (drop 18618 lo_module_0_stmts)
 nutcore_top_lookup declaration_split After pending_frame Init).
Qed.
End Third.
Module Mode.
Definition body := @Eref VarOrder.T 79597%num.
Lemma binding : CSRRegister.CSRRegister.binding lo_module_0_stmts
 79598%num 1 76051%num 19128 19162 body.
Proof. vm_compute; repeat split; reflexivity. Qed.
Lemma declaration_split : lo_module_0_stmts = take 19128 lo_module_0_stmts ++
 @Sreg VarOrder.T (L.inactive_self_register 79598%num 1 76051%num) :: drop 19129 lo_module_0_stmts.
Proof.
 have [At [Bound _]] := binding.
 rewrite {1}(L.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma drive_split : lo_module_0_stmts = take 19162 lo_module_0_stmts ++
 @Sfcnct VarOrder.T 79598%num body :: drop 19163 lo_module_0_stmts.
Proof.
 have [_ [_ [At [Bound _]]]] := binding.
 rewrite {1}(L.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 79598%num) nut_pending.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending.
Theorem next_value {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 Store.acc 79598%num (C.next_registers (view_state view)) =
 C.fit (Fuint 1) (Store.acc 79597%num (lane_store view)).
Proof.
 have [_ [_ [_ [_ [Member [Before [After Tail]]]]]]] := binding.
 have [word [Value Saved]] := lane_driver_value view 79598%num 1 76051%num
 (take 19128 lo_module_0_stmts) (drop 19129 lo_module_0_stmts)
 (take 19162 lo_module_0_stmts) (drop 19163 lo_module_0_stmts)
 body declaration_split drive_split Member Before After Tail.
 change (Some (Store.acc 79597%num (lane_store view))=Some word) in Value.
 injection Value as Eq. by rewrite Saved -Eq.
Qed.
Theorem current_carry {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) old :
 C.state_at [::] previous = Some old ->
 Store.acc 79598%num (lane_store view) = Store.acc 79598%num (C.next_registers old).
Proof.
 move=> Root. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := binding.
 exact (lane_current_carry view 79598%num 1 76051%num
 (take 19128 lo_module_0_stmts) (drop 19129 lo_module_0_stmts)
 old Root declaration_split After pending_frame).
Qed.
Theorem initialized choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc 79598%num (C.current_values st) = zeros 1 /\
 Store.acc 79598%num (C.next_registers st) = zeros 1.
Proof.
 move=> Init. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := binding.
 exact (TLBExecution.RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1
 [::lo_module_0] 0%num [::] [::] sample states lo_module_0_ports lo_module_0_stmts
 79598%num 1 76051%num (take 19128 lo_module_0_stmts) (drop 19129 lo_module_0_stmts)
 nutcore_top_lookup declaration_split After pending_frame Init).
Qed.
End Mode.
Print Assumptions Launch.next_value.
Print Assumptions Mode.next_value.
End RFJointMulStages.
