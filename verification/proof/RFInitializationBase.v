From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel LoRFRegisterFacts LoRFInitializationFacts DUTOperandRFBindings ReferenceRFStateBindings.
Module RFInitializationBase.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module E:=LoRFRegisterFacts.LoRFRegisterFacts.
Module I:=LoRFInitializationFacts.LoRFInitializationFacts.
Module S:=LoFormalExecutionFacts.LoFormalExecutionFacts.
Module D:=DUTOperandRFBindings.DUTOperandRFBindings.
Module B:=ReferenceRFStateBindings.ReferenceRFStateBindings.
(* This is the evaluator's initialization policy for lowered inactive-self
   declarations. It does not assert that the external reset input was high. *)
Lemma initialize_inactive_self_zero choices phase path prefix suffix types store regs final_store final_regs identifier width clk :
 all (E.reg_outside identifier) suffix = true ->
 R.initialize_regs choices phase path
 (prefix ++ @Sreg VarOrder.T (E.inactive_self_register identifier width clk)::suffix)
 None types store regs = Some (final_store,final_regs) ->
 Store.acc identifier final_store=nseq width false /\
 Store.acc identifier final_regs=nseq width false.
Proof.
 move=> After. rewrite I.initialize_regs_app.
 case Prefix:(R.initialize_regs choices phase path prefix None types store regs)
 => [[middle_store middle_regs]|]; last discriminate.
 cbn [R.initialize_regs E.inactive_self_register rid type clock reset C.initialization_reset].
 rewrite eqxx. move=> Run.
 have [StoreFrame RegFrame]:=I.initialize_regs_frame choices phase path suffix None types _ _ _ _ _ Run After.
 split; [rewrite StoreFrame|rewrite RegFrame]; apply Store.acc_upd_eq; exact (eqxx identifier).
Qed.

(* Initial settle can evaluate input-dependent combinational logic, but its
   pending statements do not overwrite the register lane. The resetting=true
   branch returns rs0 directly and does not run the ordinary edge drivers. *)
Lemma initial_evaluation_register_zero choices phase fuel modules mi path previous inputs states
 ports statements identifier width clk decl_prefix decl_suffix :
 C.find_module mi modules=Some (@FInmod VarOrder.T mi ports statements) ->
 statements=decl_prefix ++ @Sreg VarOrder.T (E.inactive_self_register identifier width clk)::decl_suffix ->
 all (E.reg_outside identifier) decl_suffix=true ->
 all (S.outside_targets identifier) (C.pending statements)=true ->
 R.eval_module choices phase fuel modules mi path previous inputs true=Some states ->
 exists state,C.state_at path states=Some state /\
 Store.acc identifier (C.current_values state)=nseq width false /\
 Store.acc identifier (C.next_registers state)=nseq width false.
Proof.
 move=> Lookup Declaration After Outside.
 destruct fuel as [|fuel]; first discriminate.
 cbn [R.eval_module]. rewrite Lookup. move=> Run.
 case Guard:(all (fun p=>C.explicit (C.port_type p)) ports && all C.supported statements &&
 uniq (map C.port_id ports ++ flatten (map C.declared statements)) &&
 uniq (flatten (map C.drivers statements)) && C.valid_sample ports inputs) in Run; last discriminate.
 case Init:(R.initialize_regs choices phase path statements None
 (LoFirrtl.upd_typenv_fports (filter C.is_input ports) (TE.empty _))
 (C.input_store inputs) Store.empty) => [[initial_store initial_regs]|] in Run; last discriminate.
 case Settled:(R.settle choices phase path modules (C.initial_memories statements) Store.empty
 (fun child child_path child_inputs=>R.eval_module choices phase fuel modules child child_path previous child_inputs true)
 (size(C.pending statements)) (C.pending statements) (map fst inputs ++ C.reg_ids statements)
 initial_store (C.type_env ports statements) [::]) => [[[[values types] known] children]|] in Run; last discriminate.
 case Outputs:(C.all_known (map C.port_id (filter (fun q=>~~ C.is_input q) ports)) known) in Run; last discriminate.
 move: Run => [<-].
 have InitCopy:=Init. rewrite Declaration in InitCopy.
 have [InitS InitR]:=initialize_inactive_self_zero choices phase path decl_prefix decl_suffix
 (LoFirrtl.upd_typenv_fports (filter C.is_input ports) (TE.empty _))
 (C.input_store inputs) Store.empty initial_store initial_regs identifier width clk After InitCopy.
 eexists; split; first by cbn; rewrite eqseqE eqxx.
 split; last exact InitR.
 have Frame:Store.acc identifier values=Store.acc identifier initial_store.
 { eapply S.settle_store_frame; [exact Settled|exact Outside]. }
 exact (eq_trans Frame InitS).

Qed.

Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Theorem initial_rf_lanes_zero choices inputs states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true=Some states ->
 exists state,C.state_at [::] states=Some state /\
 Store.acc (45960%num)(C.current_values state)=nseq 64 false /\
 Store.acc (45957%num)(C.current_values state)=nseq 64 false /\
 Store.acc (9759%num)(C.current_values state)=nseq 64 false /\
 Store.acc (9757%num)(C.current_values state)=nseq 64 false /\
 Store.acc (45960%num)(C.next_registers state)=nseq 64 false /\
 Store.acc (45957%num)(C.next_registers state)=nseq 64 false /\
 Store.acc (9759%num)(C.next_registers state)=nseq 64 false /\
 Store.acc (9757%num)(C.next_registers state)=nseq 64 false.
Proof.
 move=> Run.
 have [state0 [Root0 [Current0 Next0]]]:=initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states lo_module_0_ports lo_module_0_stmts
 (45960%num) 64 (8145%num) D.rs1_decl_prefix D.rs1_decl_suffix
 Logic.eq_refl D.rs1_decl_split D.rs1_decl_after D.rs1_pending_frame Run.
 have [state1 [Root1 [Current1 Next1]]]:=initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states lo_module_0_ports lo_module_0_stmts
 (45957%num) 64 (8145%num) D.rs2_decl_prefix D.rs2_decl_suffix
 Logic.eq_refl D.rs2_decl_split D.rs2_decl_after D.rs2_pending_frame Run.
 have [state2 [Root2 [Current2 Next2]]]:=initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states lo_module_0_ports lo_module_0_stmts
 (9759%num) 64 (8903%num) B.x2_decl_prefix B.x2_decl_suffix
 Logic.eq_refl B.x2_decl_split B.x2_no_later_decl B.x2_pending_frame Run.
 have [state3 [Root3 [Current3 Next3]]]:=initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states lo_module_0_ports lo_module_0_stmts
 (9757%num) 64 (8903%num) B.x3_decl_prefix B.x3_decl_suffix
 Logic.eq_refl B.x3_decl_split B.x3_no_later_decl B.x3_pending_frame Run.
 rewrite Root0 in Root1 Root2 Root3.
 have Equal1:=Some_inj Root1. have Equal2:=Some_inj Root2. have Equal3:=Some_inj Root3.
 subst state1 state2 state3.
 exists state0. repeat split; assumption.
Qed.
Print Assumptions initialize_inactive_self_zero.
Print Assumptions initial_evaluation_register_zero.
Print Assumptions initial_rf_lanes_zero.
End RFInitializationBase.
