From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets TypeFlowCertificates LoExpressionFacts LoRFInitializationFacts MUL64Arithmetic.
From NutFixed Require Import DUTAdd64Cone RFPortBitwise.
Strategy -100 [nut_pending nut_initial_known].
Lemma mul_frame x : x \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts ->
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets x) nut_pending.
Proof.
 move=> Member. have Known : x \in nut_initial_known.
 { by rewrite /nut_initial_known mem_cat Member orbT. }
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> In.
 exact (nut_pending_targets_disjoint_initial_known x In
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ Known)).
Qed.
Module MDURegisterTransport.
Definition inactive_register identifier typ clk:freg VarOrder.T :=
 @mk_freg VarOrder.T identifier typ clk(@Rst VarOrder.T(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T identifier)).
Lemma reset_fit choices phase path prefix suffix ks store types raw final identifier typ clk:
 all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier)prefix=true ->
 all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier)suffix=true ->
 LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase path(prefix++@Sreg VarOrder.T(inactive_register identifier typ clk)::suffix)ks store types raw=Some final ->
 Store.acc identifier final=LoCircuit.LoCircuit.fit typ(Store.acc identifier raw).
Proof.
 move=>Before After. rewrite LoRFRegisterFacts.LoRFRegisterFacts.reset_and_fit_app.
 case Prefix:(LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase path prefix ks store types raw)=>[middle|];last discriminate.
 have Held:=LoRFRegisterFacts.LoRFRegisterFacts.reset_and_fit_frame choices phase path prefix ks store types _ _ _ Prefix Before.
 cbn[LoFormalCircuit.LoFormalCircuit.reset_and_fit inactive_register rid type clock reset LoCircuit.LoCircuit.ready LoCircuit.LoCircuit.refs LoFormalExpr.LoFormalExpr.formal_value LoFormalExpr.LoFormalExpr.formal_value_at].
 case Clock:(Store.acc clk store !=[::true]);first discriminate.
 cbn[LoCircuit.LoCircuit.ready LoCircuit.LoCircuit.refs].
 case Ready:(LoCircuit.LoCircuit.ready(@Econst VarOrder.T(Fuint 1)[::false])ks&&LoCircuit.LoCircuit.ready(@Eref VarOrder.T identifier)ks);last discriminate.
 move=>Run.
 have Frame:=LoRFRegisterFacts.LoRFRegisterFacts.reset_and_fit_frame choices phase path suffix ks store types _ _ _ Run After.
 rewrite Frame Store.acc_upd_eq;last exact(eqxx identifier). by rewrite Held.
Qed.
Lemma initialize_held choices phase path prefix suffix previous types store regs final_store final_regs identifier typ clk:
 all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier)suffix=true ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase path(prefix++@Sreg VarOrder.T(inactive_register identifier typ clk)::suffix)(Some previous)types store regs=Some(final_store,final_regs) ->
 Store.acc identifier final_store=Store.acc identifier(LoCircuit.LoCircuit.next_registers previous).
Proof.
 move=>After. rewrite LoRFInitializationFacts.LoRFInitializationFacts.initialize_regs_app.
 case Prefix:(LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase path prefix(Some previous)types store regs)=>[[middle_store middle_regs]|];last discriminate.
 cbn[LoFormalCircuit.LoFormalCircuit.initialize_regs inactive_register rid type clock reset LoCircuit.LoCircuit.initialization_reset].
 rewrite eqxx. move=>Run.
 have[Frame _]:=LoRFInitializationFacts.LoRFInitializationFacts.initialize_regs_frame choices phase path suffix(Some previous)types _ _ _ _ _ Run After.
 rewrite Frame Store.acc_upd_eq;[reflexivity|exact(eqxx identifier)].
Qed.
Theorem reference_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states)
 identifier typ clk dp ds cp cs source:
 lo_module_0_stmts=dp++@Sreg VarOrder.T(inactive_register identifier typ clk)::ds ->
 lo_module_0_stmts=cp++@Sfcnct VarOrder.T identifier(@Eref VarOrder.T source)::cs ->
 identifier \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts ->
 all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier)dp=true ->
 all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier)ds=true ->
 all(TLBRegisterProjection.register_outside identifier)cs=true ->
 Store.acc identifier(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit typ(Store.acc source(ActualRegisterLane.lane_store view)).
Proof.
 move=>Decl Drive Member Before After Tail.
 have Drives:=ActualFlatEdgeView.view_drives view. rewrite {1}Drive in Drives.
 have[word[Ready[Value Raw]]]:=TLBRegisterProjection.register_drives_connection_projection choices phase[::]cp cs(LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)(ActualFlatEdgeView.view_known view)(ActualRegisterLane.lane_store view)(ActualFlatEdgeView.view_types view)(ActualFlatEdgeView.view_initial_regs view)(ActualFlatEdgeView.view_raw_regs view)identifier(@Eref VarOrder.T source)Member Tail Drives.
 change(Some(Store.acc source(ActualRegisterLane.lane_store view))=Some word)in Value.
 have Same:=Some_inj Value.
 have Fits:=ActualFlatEdgeView.view_fits view. rewrite Decl in Fits.
 have Next:=reset_fit choices phase[::]dp ds _ _ _ _ _ identifier typ clk Before After Fits.
 by rewrite Next Raw -Same.
Qed.
Theorem current_carry {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states)
 identifier typ clk dp ds old:
 LoCircuit.LoCircuit.state_at[::]previous=Some old ->
 lo_module_0_stmts=dp++@Sreg VarOrder.T(inactive_register identifier typ clk)::ds ->
 all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier)ds=true ->
 all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets identifier)(LoCircuit.LoCircuit.pending lo_module_0_stmts)=true ->
 Store.acc identifier(ActualRegisterLane.lane_store view)=Store.acc identifier(LoCircuit.LoCircuit.next_registers old).
Proof.
 move=>Previous Decl After Outside.
 have Initialize:=ActualFlatEdgeView.view_initialize view. rewrite Previous Decl in Initialize.
 have Init:=initialize_held choices phase[::]dp ds old _ _ _ _ _ identifier typ clk After Initialize.
 have Frame:Store.acc identifier(ActualRegisterLane.lane_store view)=Store.acc identifier(ActualFlatEdgeView.view_initial_store view).
 { eapply LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame;[exact(ActualFlatEdgeView.view_settle view)|exact Outside]. }
 by rewrite Frame Init.
Qed.
End MDURegisterTransport.
Module MDUMultiplierRegister44890.
Definition dp:=take 18616 lo_module_0_stmts.
Definition ds:=drop 18617 lo_module_0_stmts.
Definition cp:=take 18634 lo_module_0_stmts.
Definition cs:=drop 18635 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.inactive_register 80105%num (Fuint 1) 79619%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18616=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18616<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18634=@Sfcnct VarOrder.T 80105%num(@Eref VarOrder.T 80107%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:18634<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 80105%num(@Eref VarOrder.T 80107%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:80105%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80105%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80105%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 80105%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 80105%num)nut_pending=true.
Proof. exact (mul_frame _ member). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 80105%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 80107%num(ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.reference_next view 80105%num (Fuint 1) 79619%num dp ds cp cs 80107%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 80105%num(ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 80107%num(ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.current_carry v1 80105%num (Fuint 1) 79619%num dp ds (ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
End MDUMultiplierRegister44890.
Module MDUMultiplierRegister44891.
Definition dp:=take 18617 lo_module_0_stmts.
Definition ds:=drop 18618 lo_module_0_stmts.
Definition cp:=take 18635 lo_module_0_stmts.
Definition cs:=drop 18636 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.inactive_register 80106%num (Fuint 1) 79619%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18617=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18617<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18635=@Sfcnct VarOrder.T 80106%num(@Eref VarOrder.T 80105%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:18635<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 80106%num(@Eref VarOrder.T 80105%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:80106%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80106%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80106%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 80106%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 80106%num)nut_pending=true.
Proof. exact (mul_frame _ member). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 80106%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 80105%num(ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.reference_next view 80106%num (Fuint 1) 79619%num dp ds cp cs 80105%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 80106%num(ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 80105%num(ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.current_carry v1 80106%num (Fuint 1) 79619%num dp ds (ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
End MDUMultiplierRegister44891.
Module MDUMultiplierRegister44892.
Definition dp:=take 18615 lo_module_0_stmts.
Definition ds:=drop 18616 lo_module_0_stmts.
Definition cp:=take 18633 lo_module_0_stmts.
Definition cs:=drop 18634 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.inactive_register 80107%num (Fuint 1) 79619%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18615=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18615<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18633=@Sfcnct VarOrder.T 80107%num(@Eref VarOrder.T 80108%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:18633<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 80107%num(@Eref VarOrder.T 80108%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:80107%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80107%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80107%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 80107%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 80107%num)nut_pending=true.
Proof. exact (mul_frame _ member). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 80107%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 80108%num(ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.reference_next view 80107%num (Fuint 1) 79619%num dp ds cp cs 80108%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 80107%num(ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 80108%num(ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.current_carry v1 80107%num (Fuint 1) 79619%num dp ds (ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
End MDUMultiplierRegister44892.
Module MDUMultiplierRegister44893.
Definition dp:=take 18614 lo_module_0_stmts.
Definition ds:=drop 18615 lo_module_0_stmts.
Definition cp:=take 18632 lo_module_0_stmts.
Definition cs:=drop 18633 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.inactive_register 80108%num (Fuint 1) 79619%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18614=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18614<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18632=@Sfcnct VarOrder.T 80108%num(@Eref VarOrder.T 80109%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:18632<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 80108%num(@Eref VarOrder.T 80109%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:80108%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80108%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80108%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 80108%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 80108%num)nut_pending=true.
Proof. exact (mul_frame _ member). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 80108%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 80109%num(ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.reference_next view 80108%num (Fuint 1) 79619%num dp ds cp cs 80109%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 80108%num(ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 80109%num(ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.current_carry v1 80108%num (Fuint 1) 79619%num dp ds (ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
End MDUMultiplierRegister44893.
Module MDUMultiplierRegister44895.
Definition dp:=take 18610 lo_module_0_stmts.
Definition ds:=drop 18611 lo_module_0_stmts.
Definition cp:=take 18630 lo_module_0_stmts.
Definition cs:=drop 18631 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.inactive_register 80110%num (Fsint 130) 79619%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18610=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18610<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18630=@Sfcnct VarOrder.T 80110%num(@Eref VarOrder.T 80112%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:18630<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 80110%num(@Eref VarOrder.T 80112%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:80110%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80110%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80110%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 80110%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 80110%num)nut_pending=true.
Proof. exact (mul_frame _ member). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 80110%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fsint 130)(Store.acc 80112%num(ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.reference_next view 80110%num (Fsint 130) 79619%num dp ds cp cs 80112%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 80110%num(ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fsint 130)(Store.acc 80112%num(ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.current_carry v1 80110%num (Fsint 130) 79619%num dp ds (ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
End MDUMultiplierRegister44895.
Module MDUMultiplierRegister44896.
Definition dp:=take 18611 lo_module_0_stmts.
Definition ds:=drop 18612 lo_module_0_stmts.
Definition cp:=take 18631 lo_module_0_stmts.
Definition cs:=drop 18632 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.inactive_register 80111%num (Fsint 130) 79619%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18611=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18611<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18631=@Sfcnct VarOrder.T 80111%num(@Eref VarOrder.T 80110%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:18631<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 80111%num(@Eref VarOrder.T 80110%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:80111%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80111%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80111%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 80111%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 80111%num)nut_pending=true.
Proof. exact (mul_frame _ member). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 80111%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fsint 130)(Store.acc 80110%num(ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.reference_next view 80111%num (Fsint 130) 79619%num dp ds cp cs 80110%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 80111%num(ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fsint 130)(Store.acc 80110%num(ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.current_carry v1 80111%num (Fsint 130) 79619%num dp ds (ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
End MDUMultiplierRegister44896.
Module MDUMultiplierRegister44897.
Definition dp:=take 18609 lo_module_0_stmts.
Definition ds:=drop 18610 lo_module_0_stmts.
Definition cp:=take 18629 lo_module_0_stmts.
Definition cs:=drop 18630 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.inactive_register 80112%num (Fsint 130) 79619%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18609=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18609<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18629=@Sfcnct VarOrder.T 80112%num(@Eref VarOrder.T 80113%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:18629<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 80112%num(@Eref VarOrder.T 80113%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:80112%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80112%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80112%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 80112%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 80112%num)nut_pending=true.
Proof. exact (mul_frame _ member). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 80112%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fsint 130)(Store.acc 80113%num(ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.reference_next view 80112%num (Fsint 130) 79619%num dp ds cp cs 80113%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 80112%num(ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fsint 130)(Store.acc 80113%num(ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.current_carry v1 80112%num (Fsint 130) 79619%num dp ds (ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
End MDUMultiplierRegister44897.
Module MDUMultiplierRegister44899.
Definition dp:=take 18606 lo_module_0_stmts.
Definition ds:=drop 18607 lo_module_0_stmts.
Definition cp:=take 18628 lo_module_0_stmts.
Definition cs:=drop 18629 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.inactive_register 80114%num (Fuint 65) 79619%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18606=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18606<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18628=@Sfcnct VarOrder.T 80114%num(@Eref VarOrder.T 79613%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:18628<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 80114%num(@Eref VarOrder.T 79613%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:80114%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80114%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80114%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 80114%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 80114%num)nut_pending=true.
Proof. exact (mul_frame _ member). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 80114%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 79613%num(ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.reference_next view 80114%num (Fuint 65) 79619%num dp ds cp cs 79613%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 80114%num(ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 79613%num(ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.current_carry v1 80114%num (Fuint 65) 79619%num dp ds (ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
End MDUMultiplierRegister44899.
Module MDUMultiplierRegister44900.
Definition dp:=take 18604 lo_module_0_stmts.
Definition ds:=drop 18605 lo_module_0_stmts.
Definition cp:=take 18627 lo_module_0_stmts.
Definition cs:=drop 18628 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.inactive_register 80115%num (Fuint 65) 79619%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18604=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18604<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18627=@Sfcnct VarOrder.T 80115%num(@Eref VarOrder.T 79615%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:18627<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 80115%num(@Eref VarOrder.T 79615%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:80115%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80115%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80115%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 80115%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 80115%num)nut_pending=true.
Proof. exact (mul_frame _ member). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 80115%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 79615%num(ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.reference_next view 80115%num (Fuint 65) 79619%num dp ds cp cs 79615%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 80115%num(ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 79615%num(ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.current_carry v1 80115%num (Fuint 65) 79619%num dp ds (ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
End MDUMultiplierRegister44900.
Module MDUMultiplierPipelineAlignment.
Theorem four_edge_alignment choices p0 p1 p2 p3 p4 older i0 s0 i1 s1 i2 s2 i3 s3 i4 s4
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:ActualFlatEdgeView.edge_view choices p2 s1 i2 s2)
 (v3:ActualFlatEdgeView.edge_view choices p3 s2 i3 s3)
 (v4:ActualFlatEdgeView.edge_view choices p4 s3 i4 s4):
Store.acc 80106%num(ActualRegisterLane.lane_store v4)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 80109%num(ActualRegisterLane.lane_store v0)) /\
Store.acc 80115%num(ActualRegisterLane.lane_store v1)=LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 79615%num(ActualRegisterLane.lane_store v0)) /\
Store.acc 80114%num(ActualRegisterLane.lane_store v1)=LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 79613%num(ActualRegisterLane.lane_store v0)) /\
Store.acc 80111%num(ActualRegisterLane.lane_store v4)=LoCircuit.LoCircuit.fit(Fsint 130)(LoCircuit.LoCircuit.fit(Fsint 130)(LoCircuit.LoCircuit.fit(Fsint 130)(Store.acc 80113%num(ActualRegisterLane.lane_store v1)))).
Proof.
 repeat split.
 - rewrite(MDUMultiplierRegister44891.actual_current choices _ _ _ _ _ _ _ v3 v4).
   rewrite(MDUMultiplierRegister44890.actual_current choices _ _ _ _ _ _ _ v2 v3).
   rewrite(MDUMultiplierRegister44892.actual_current choices _ _ _ _ _ _ _ v1 v2).
   rewrite(MDUMultiplierRegister44893.actual_current choices _ _ _ _ _ _ _ v0 v1).
   by rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 - exact(MDUMultiplierRegister44900.actual_current choices _ _ _ _ _ _ _ v0 v1).
 - exact(MDUMultiplierRegister44899.actual_current choices _ _ _ _ _ _ _ v0 v1).
 - rewrite(MDUMultiplierRegister44896.actual_current choices _ _ _ _ _ _ _ v3 v4).
   rewrite(MDUMultiplierRegister44895.actual_current choices _ _ _ _ _ _ _ v2 v3).
   rewrite(MDUMultiplierRegister44897.actual_current choices _ _ _ _ _ _ _ v1 v2).
   reflexivity.
Qed.
End MDUMultiplierPipelineAlignment.
Print Assumptions MDUMultiplierPipelineAlignment.four_edge_alignment.
