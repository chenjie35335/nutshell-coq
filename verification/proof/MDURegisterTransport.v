From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel.
From NutProof Require TLBRegisterProjection ActualFlatEdgeView ActualRegisterLane LoRFRegisterFacts LoRFInitializationFacts.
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
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 identifier typ clk dp ds cp cs source:
 lo_module_0_stmts=dp++@Sreg VarOrder.T(inactive_register identifier typ clk)::ds ->
 lo_module_0_stmts=cp++@Sfcnct VarOrder.T identifier(@Eref VarOrder.T source)::cs ->
 identifier \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts ->
 all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier)dp=true ->
 all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier)ds=true ->
 all(TLBRegisterProjection.register_outside identifier)cs=true ->
 Store.acc identifier(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit typ(Store.acc source(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Decl Drive Member Before After Tail.
 have Drives:=ActualFlatEdgeView.ActualFlatEdgeView.view_drives view. rewrite {1}Drive in Drives.
 have[word[Ready[Value Raw]]]:=TLBRegisterProjection.register_drives_connection_projection choices phase[::]cp cs(LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)(ActualFlatEdgeView.ActualFlatEdgeView.view_known view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualFlatEdgeView.ActualFlatEdgeView.view_initial_regs view)(ActualFlatEdgeView.ActualFlatEdgeView.view_raw_regs view)identifier(@Eref VarOrder.T source)Member Tail Drives.
 change(Some(Store.acc source(ActualRegisterLane.ActualRegisterLane.lane_store view))=Some word)in Value.
 have Same:=Some_inj Value.
 have Fits:=ActualFlatEdgeView.ActualFlatEdgeView.view_fits view. rewrite Decl in Fits.
 have Next:=reset_fit choices phase[::]dp ds _ _ _ _ _ identifier typ clk Before After Fits.
 by rewrite Next Raw -Same.
Qed.
Theorem current_carry {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 identifier typ clk dp ds old:
 LoCircuit.LoCircuit.state_at[::]previous=Some old ->
 lo_module_0_stmts=dp++@Sreg VarOrder.T(inactive_register identifier typ clk)::ds ->
 all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier)ds=true ->
 all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets identifier)(LoCircuit.LoCircuit.pending lo_module_0_stmts)=true ->
 Store.acc identifier(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc identifier(LoCircuit.LoCircuit.next_registers old).
Proof.
 move=>Previous Decl After Outside.
 have Initialize:=ActualFlatEdgeView.ActualFlatEdgeView.view_initialize view. rewrite Previous Decl in Initialize.
 have Init:=initialize_held choices phase[::]dp ds old _ _ _ _ _ identifier typ clk After Initialize.
 have Frame:Store.acc identifier(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc identifier(ActualFlatEdgeView.ActualFlatEdgeView.view_initial_store view).
 { eapply LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame;[exact(ActualFlatEdgeView.ActualFlatEdgeView.view_settle view)|exact Outside]. }
 by rewrite Frame Init.
Qed.
Print Assumptions reference_next.
Print Assumptions current_carry.
End MDURegisterTransport.
