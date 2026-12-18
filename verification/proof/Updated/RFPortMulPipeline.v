From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets TypeFlowCertificates LoExpressionFacts LoRFInitializationFacts MUL64Arithmetic.
From NutUpdated Require Import DUTAdd64Cone RFPortBitwise.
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
Definition dp:=take 18610 lo_module_0_stmts.
Definition ds:=drop 18611 lo_module_0_stmts.
Definition cp:=take 18628 lo_module_0_stmts.
Definition cs:=drop 18629 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.inactive_register 80093%num (Fuint 1) 79607%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18610=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18610<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18628=@Sfcnct VarOrder.T 80093%num(@Eref VarOrder.T 80095%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:18628<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 80093%num(@Eref VarOrder.T 80095%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:80093%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80093%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80093%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 80093%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 80093%num)nut_pending=true.
Proof. exact (mul_frame _ member). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 80093%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 80095%num(ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.reference_next view 80093%num (Fuint 1) 79607%num dp ds cp cs 80095%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 80093%num(ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 80095%num(ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.current_carry v1 80093%num (Fuint 1) 79607%num dp ds (ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
End MDUMultiplierRegister44890.
Module MDUMultiplierRegister44891.
Definition dp:=take 18611 lo_module_0_stmts.
Definition ds:=drop 18612 lo_module_0_stmts.
Definition cp:=take 18629 lo_module_0_stmts.
Definition cs:=drop 18630 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.inactive_register 80094%num (Fuint 1) 79607%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18611=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18611<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18629=@Sfcnct VarOrder.T 80094%num(@Eref VarOrder.T 80093%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:18629<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 80094%num(@Eref VarOrder.T 80093%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:80094%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80094%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80094%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 80094%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 80094%num)nut_pending=true.
Proof. exact (mul_frame _ member). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 80094%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 80093%num(ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.reference_next view 80094%num (Fuint 1) 79607%num dp ds cp cs 80093%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 80094%num(ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 80093%num(ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.current_carry v1 80094%num (Fuint 1) 79607%num dp ds (ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
End MDUMultiplierRegister44891.
Module MDUMultiplierRegister44892.
Definition dp:=take 18609 lo_module_0_stmts.
Definition ds:=drop 18610 lo_module_0_stmts.
Definition cp:=take 18627 lo_module_0_stmts.
Definition cs:=drop 18628 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.inactive_register 80095%num (Fuint 1) 79607%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18609=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18609<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18627=@Sfcnct VarOrder.T 80095%num(@Eref VarOrder.T 80096%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:18627<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 80095%num(@Eref VarOrder.T 80096%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:80095%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80095%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80095%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 80095%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 80095%num)nut_pending=true.
Proof. exact (mul_frame _ member). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 80095%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 80096%num(ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.reference_next view 80095%num (Fuint 1) 79607%num dp ds cp cs 80096%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 80095%num(ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 80096%num(ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.current_carry v1 80095%num (Fuint 1) 79607%num dp ds (ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
End MDUMultiplierRegister44892.
Module MDUMultiplierRegister44893.
Definition dp:=take 18608 lo_module_0_stmts.
Definition ds:=drop 18609 lo_module_0_stmts.
Definition cp:=take 18626 lo_module_0_stmts.
Definition cs:=drop 18627 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.inactive_register 80096%num (Fuint 1) 79607%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18608=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18608<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18626=@Sfcnct VarOrder.T 80096%num(@Eref VarOrder.T 80097%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:18626<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 80096%num(@Eref VarOrder.T 80097%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:80096%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80096%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80096%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 80096%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 80096%num)nut_pending=true.
Proof. exact (mul_frame _ member). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 80096%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 80097%num(ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.reference_next view 80096%num (Fuint 1) 79607%num dp ds cp cs 80097%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 80096%num(ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 80097%num(ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.current_carry v1 80096%num (Fuint 1) 79607%num dp ds (ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
End MDUMultiplierRegister44893.
Module MDUMultiplierRegister44895.
Definition dp:=take 18604 lo_module_0_stmts.
Definition ds:=drop 18605 lo_module_0_stmts.
Definition cp:=take 18624 lo_module_0_stmts.
Definition cs:=drop 18625 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.inactive_register 80098%num (Fsint 130) 79607%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18604=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18604<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18624=@Sfcnct VarOrder.T 80098%num(@Eref VarOrder.T 80100%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:18624<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 80098%num(@Eref VarOrder.T 80100%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:80098%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80098%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80098%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 80098%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 80098%num)nut_pending=true.
Proof. exact (mul_frame _ member). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 80098%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fsint 130)(Store.acc 80100%num(ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.reference_next view 80098%num (Fsint 130) 79607%num dp ds cp cs 80100%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 80098%num(ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fsint 130)(Store.acc 80100%num(ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.current_carry v1 80098%num (Fsint 130) 79607%num dp ds (ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
End MDUMultiplierRegister44895.
Module MDUMultiplierRegister44896.
Definition dp:=take 18605 lo_module_0_stmts.
Definition ds:=drop 18606 lo_module_0_stmts.
Definition cp:=take 18625 lo_module_0_stmts.
Definition cs:=drop 18626 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.inactive_register 80099%num (Fsint 130) 79607%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18605=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18605<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18625=@Sfcnct VarOrder.T 80099%num(@Eref VarOrder.T 80098%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:18625<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 80099%num(@Eref VarOrder.T 80098%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:80099%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80099%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80099%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 80099%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 80099%num)nut_pending=true.
Proof. exact (mul_frame _ member). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 80099%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fsint 130)(Store.acc 80098%num(ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.reference_next view 80099%num (Fsint 130) 79607%num dp ds cp cs 80098%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 80099%num(ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fsint 130)(Store.acc 80098%num(ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.current_carry v1 80099%num (Fsint 130) 79607%num dp ds (ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
End MDUMultiplierRegister44896.
Module MDUMultiplierRegister44897.
Definition dp:=take 18603 lo_module_0_stmts.
Definition ds:=drop 18604 lo_module_0_stmts.
Definition cp:=take 18623 lo_module_0_stmts.
Definition cs:=drop 18624 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.inactive_register 80100%num (Fsint 130) 79607%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18603=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18603<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18623=@Sfcnct VarOrder.T 80100%num(@Eref VarOrder.T 80101%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:18623<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 80100%num(@Eref VarOrder.T 80101%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:80100%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80100%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80100%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 80100%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 80100%num)nut_pending=true.
Proof. exact (mul_frame _ member). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 80100%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fsint 130)(Store.acc 80101%num(ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.reference_next view 80100%num (Fsint 130) 79607%num dp ds cp cs 80101%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 80100%num(ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fsint 130)(Store.acc 80101%num(ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.current_carry v1 80100%num (Fsint 130) 79607%num dp ds (ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
End MDUMultiplierRegister44897.
Module MDUMultiplierRegister44899.
Definition dp:=take 18600 lo_module_0_stmts.
Definition ds:=drop 18601 lo_module_0_stmts.
Definition cp:=take 18622 lo_module_0_stmts.
Definition cs:=drop 18623 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.inactive_register 80102%num (Fuint 65) 79607%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18600=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18600<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18622=@Sfcnct VarOrder.T 80102%num(@Eref VarOrder.T 79601%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:18622<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 80102%num(@Eref VarOrder.T 79601%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:80102%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80102%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80102%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 80102%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 80102%num)nut_pending=true.
Proof. exact (mul_frame _ member). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 80102%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 79601%num(ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.reference_next view 80102%num (Fuint 65) 79607%num dp ds cp cs 79601%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 80102%num(ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 79601%num(ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.current_carry v1 80102%num (Fuint 65) 79607%num dp ds (ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
End MDUMultiplierRegister44899.
Module MDUMultiplierRegister44900.
Definition dp:=take 18598 lo_module_0_stmts.
Definition ds:=drop 18599 lo_module_0_stmts.
Definition cp:=take 18621 lo_module_0_stmts.
Definition cs:=drop 18622 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.inactive_register 80103%num (Fuint 65) 79607%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18598=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18598<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18621=@Sfcnct VarOrder.T 80103%num(@Eref VarOrder.T 79603%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:18621<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 80103%num(@Eref VarOrder.T 79603%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:80103%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80103%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 80103%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 80103%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 80103%num)nut_pending=true.
Proof. exact (mul_frame _ member). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 80103%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 79603%num(ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.reference_next view 80103%num (Fuint 65) 79607%num dp ds cp cs 79603%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 80103%num(ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 79603%num(ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.current_carry v1 80103%num (Fuint 65) 79607%num dp ds (ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.view_root v0)declaration after pending_frame).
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
Store.acc 80094%num(ActualRegisterLane.lane_store v4)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 80097%num(ActualRegisterLane.lane_store v0)) /\
Store.acc 80103%num(ActualRegisterLane.lane_store v1)=LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 79603%num(ActualRegisterLane.lane_store v0)) /\
Store.acc 80102%num(ActualRegisterLane.lane_store v1)=LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 79601%num(ActualRegisterLane.lane_store v0)) /\
Store.acc 80099%num(ActualRegisterLane.lane_store v4)=LoCircuit.LoCircuit.fit(Fsint 130)(LoCircuit.LoCircuit.fit(Fsint 130)(LoCircuit.LoCircuit.fit(Fsint 130)(Store.acc 80101%num(ActualRegisterLane.lane_store v1)))).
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
