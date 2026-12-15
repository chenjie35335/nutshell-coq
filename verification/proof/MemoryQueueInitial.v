From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane LoInputKeys LoRFRegisterFacts LoRFInitializationFacts LoInitialRegisterSnapshot MemoryQueueStateBindings MemoryQueueStateCarry MemoryQueueControlStep MemoryQueueControlEdge MemoryQueueContentsEdge MemoryQueueAcceptedWrite MemoryQueueOrder MemoryQueueHistory.
Module MemoryQueueInitial.




Lemma initialize_zero choices phase path prefix suffix types store regs final_store final_regs identifier clk :
 all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier) suffix=true ->
 firrtl.LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase path
 (prefix ++ @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register identifier 1 clk)::suffix)
 None types store regs=Some (final_store,final_regs) ->
 Store.acc identifier final_regs=[::false].
Proof.
 move=> After. rewrite LoRFInitializationFacts.LoRFInitializationFacts.initialize_regs_app.
 case Prefix: (firrtl.LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase path prefix None types store regs) => [[middle_store middle_regs]|]; last discriminate.
 cbn [firrtl.LoFormalCircuit.LoFormalCircuit.initialize_regs LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register rid type clock reset firrtl.LoFormalCircuit.LoFormalCircuit.C.initialization_reset].
 rewrite eqxx. move=> Run.
 have [_ RegFrame] := LoRFInitializationFacts.LoRFInitializationFacts.initialize_regs_frame choices phase path suffix None types _ _ _ _ _ Run After.
 rewrite RegFrame Store.acc_upd_eq; first reflexivity. exact (eqxx identifier).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env.
Theorem initial_controls choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true=Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states=Some state /\
 forall lane, Store.acc (MemoryQueueStateBindings.MemoryQueueStateBindings.reg lane) (firrtl.LoCircuit.LoCircuit.next_registers state)=[::false].
Proof.
 move=> Run.
 have [state [ports [statements [store [Root [Lookup Initialize]]]]]] :=
 LoInitialRegisterSnapshot.LoInitialRegisterSnapshot.successful_initial_registers choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states Run.
 have LookupTop : firrtl.LoCircuit.LoCircuit.find_module (0%num) [::lo_module_0]=Some lo_module_0 by reflexivity.
 rewrite LookupTop in Lookup. have Equal:=Some_inj Lookup.
 have StmtsEqual:=f_equal (fun m:firrtl.LoCircuit.LoCircuit.modul=>match m with FInmod _ _ ss | FExmod _ _ ss=>ss end) Equal.
 cbn in StmtsEqual. subst statements.
 exists state. split; first exact Root. move=> lane.
 rewrite (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_split lane) in Initialize.
 exact (initialize_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial [::] (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_prefix lane) (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_suffix lane) _ _ _ _ _ (MemoryQueueStateBindings.MemoryQueueStateBindings.reg lane) (MemoryQueueStateBindings.MemoryQueueStateBindings.clock lane) (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_after lane) Initialize).
Qed.
Lemma controls_empty q state :
 (forall lane, Store.acc (MemoryQueueStateBindings.MemoryQueueStateBindings.reg lane) (firrtl.LoCircuit.LoCircuit.next_registers state)=[::false]) ->
 MemoryQueueHistory.MemoryQueueHistory.next_contents q state=[::].
Proof. move=> Zero. unfold MemoryQueueHistory.MemoryQueueHistory.next_contents. rewrite !Zero. reflexivity. Qed.
Lemma initial_current_zero choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) initial lane :
 firrtl.LoCircuit.LoCircuit.state_at [::] previous=Some initial ->
 (forall lane, Store.acc (MemoryQueueStateBindings.MemoryQueueStateBindings.reg lane) (firrtl.LoCircuit.LoCircuit.next_registers initial)=[::false]) ->
 Store.acc (MemoryQueueStateBindings.MemoryQueueStateBindings.reg lane) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=> Root Zero.
 have Carry := ActualRegisterLane.ActualRegisterLane.lane_current_carry view (MemoryQueueStateBindings.MemoryQueueStateBindings.reg lane) 1 (MemoryQueueStateBindings.MemoryQueueStateBindings.clock lane)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_prefix lane) (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_suffix lane) initial Root (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_split lane) (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_after lane) (MemoryQueueStateCarry.MemoryQueueStateCarry.pending_frame lane).
 rewrite Carry. exact (Zero lane).
Qed.
Theorem first_state_step q choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) initial :
 firrtl.LoCircuit.LoCircuit.state_at [::] previous=Some initial ->
 (forall lane, Store.acc (MemoryQueueStateBindings.MemoryQueueStateBindings.reg lane) (firrtl.LoCircuit.LoCircuit.next_registers initial)=[::false]) ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false=Some states ->
 MemoryQueueHistory.MemoryQueueHistory.next_contents q (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)=MemoryQueueHistory.MemoryQueueHistory.advance (MemoryQueueHistory.MemoryQueueHistory.event_of q (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) [::].
Proof.
 move=> Root Zero Run.
 have Ve:=initial_current_zero choices phase previous inputs states view initial (MemoryQueueControlEdge.MemoryQueueControlEdge.enq_lane q) Root Zero.
 have Vd:=initial_current_zero choices phase previous inputs states view initial (MemoryQueueControlEdge.MemoryQueueControlEdge.deq_lane q) Root Zero.
 have Vf:=initial_current_zero choices phase previous inputs states view initial (MemoryQueueControlEdge.MemoryQueueControlEdge.full_lane q) Root Zero.
 have [iv Vi] := MemoryQueueStateCarry.MemoryQueueStateCarry.connection_bit view (MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q) (MemoryQueueControlEdge.MemoryQueueControlEdge.input_source q)
 ltac:(destruct q; cbn [MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid MemoryQueueControlEdge.MemoryQueueControlEdge.input_source MemoryQueueControlBindings.MemoryQueueControlBindings.statements List.In];tauto)
 ltac:(destruct q; cbn [MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid MemoryQueueControlBindings.MemoryQueueControlBindings.wires List.In];tauto).
 have [ready Vr] := MemoryQueueStateCarry.MemoryQueueStateCarry.connection_bit view (MemoryQueueControlEdge.MemoryQueueControlEdge.output_ready q) (MemoryQueueControlEdge.MemoryQueueControlEdge.ready_source q)
 ltac:(destruct q; cbn [MemoryQueueControlEdge.MemoryQueueControlEdge.output_ready MemoryQueueControlEdge.MemoryQueueControlEdge.ready_source MemoryQueueControlBindings.MemoryQueueControlBindings.statements List.In];tauto)
 ltac:(destruct q; cbn [MemoryQueueControlEdge.MemoryQueueControlEdge.output_ready MemoryQueueControlBindings.MemoryQueueControlBindings.wires List.In];tauto).
 have [Te [Td [Tf [FE [FD [NE [ND NF]]]]]]] := MemoryQueueControlEdge.MemoryQueueControlEdge.combinational q choices phase previous inputs states view false false false iv ready Ve Vd Vf Vi Vr.
 have EN:=MemoryQueueControlStep.MemoryQueueControlStep.lane_next_from_control view (MemoryQueueControlEdge.MemoryQueueControlEdge.enq_lane q) _ Te NE.
 have DN:=MemoryQueueControlStep.MemoryQueueControlStep.lane_next_from_control view (MemoryQueueControlEdge.MemoryQueueControlEdge.deq_lane q) _ Td ND.
 have FN:=MemoryQueueControlStep.MemoryQueueControlStep.lane_next_from_control view (MemoryQueueControlEdge.MemoryQueueControlEdge.full_lane q) _ Tf NF.
 have RD:MemoryQueueStateBindings.MemoryQueueStateBindings.reset (MemoryQueueControlEdge.MemoryQueueControlEdge.deq_lane q)=MemoryQueueControlEdge.MemoryQueueControlEdge.reset_wire q by destruct q.
 have RF:MemoryQueueStateBindings.MemoryQueueStateBindings.reset (MemoryQueueControlEdge.MemoryQueueControlEdge.full_lane q)=MemoryQueueControlEdge.MemoryQueueControlEdge.reset_wire q by destruct q.
 rewrite RD in DN. rewrite RF in FN.
 have Update:=MemoryQueueContentsEdge.MemoryQueueContentsEdge.tuple_update q choices phase previous inputs states view false (MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire false false false iv) Run Ve FE.
 have [GE GD]:=MemoryQueueControlEdge.MemoryQueueControlEdge.fire_guards false false false iv ready.
 unfold MemoryQueueHistory.MemoryQueueHistory.next_contents, MemoryQueueHistory.MemoryQueueHistory.advance, MemoryQueueHistory.MemoryQueueHistory.event_of. cbn [MemoryQueueHistory.MemoryQueueHistory.normal MemoryQueueHistory.MemoryQueueHistory.enqueue MemoryQueueHistory.MemoryQueueHistory.dequeue MemoryQueueHistory.MemoryQueueHistory.payload].
 rewrite EN DN FN FE FD.
 destruct (is_zero (Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.reset_wire q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))) eqn:Normal; rewrite ?Normal; last reflexivity.
 rewrite (MemoryQueueOrder.MemoryQueueOrder.contents_ext _ _ _ _ _ Update).
 have Order:=MemoryQueueOrder.MemoryQueueOrder.contents_step false false false (MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire false false false iv) (MemoryQueueControlEdge.MemoryQueueControlEdge.deq_fire false false false ready)
 (MemoryQueueContentsEdge.MemoryQueueContentsEdge.incoming q (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) (MemoryQueueContentsEdge.MemoryQueueContentsEdge.tuple q (MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories previous)) GE GD.
 exact Order.
Qed.
Theorem initialized_execute_history q choices reset_inputs samples initial final :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] reset_inputs true=Some initial ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] (0%num) samples initial=Some final ->
 exists state events, firrtl.LoCircuit.LoCircuit.state_at [::] final=Some state /\
 MemoryQueueHistory.MemoryQueueHistory.actual_events q choices 0 samples initial final events /\
 MemoryQueueHistory.MemoryQueueHistory.next_contents q state=MemoryQueueHistory.MemoryQueueHistory.fold_events events [::].
Proof.
 move=> Initialize Run.
 have [init [Root Zero]]:=initial_controls choices reset_inputs initial Initialize.
 destruct samples as [|input samples].
 - cbn [firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples] in Run. inversion Run; subst final.
   exists init,[::]. split; first exact Root. split; first constructor. exact (controls_empty q init Zero).
 - cbn [firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples] in Run.
   case Edge:(firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle 0) 1 [::lo_module_0] (0%num) [::] initial input false)=>[next|] in Run; last discriminate.
   have [view _]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle 0) initial input next Edge.
   have First:=first_state_step q choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle 0) initial input next view init Root Zero Edge.
   have [state [events [FinalRoot [Trace Fold]]]]:=MemoryQueueHistory.MemoryQueueHistory.execute_samples_history q choices samples 1 next final (firrtl.LoFormalExpr.LoFormalExpr.Cycle 0) initial input view Run.
   exists state,(MemoryQueueHistory.MemoryQueueHistory.event_of q (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)::events). split; first exact FinalRoot.
   split; first (econstructor;[exact Edge|exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view)|exact Trace]).
   cbn [MemoryQueueHistory.MemoryQueueHistory.fold_events foldl]. rewrite Fold First. reflexivity.
Qed.
Print Assumptions initial_controls.
Print Assumptions first_state_step.
Print Assumptions initialized_execute_history.
End MemoryQueueInitial.
