From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel LoRFRegisterFacts LoRFInitializationFacts DUTOperandRFBindings ReferenceRFStateBindings.
Module RFInitializationBase.








(* This is the evaluator's initialization policy for lowered inactive-self
   declarations. It does not assert that the external reset input was high. *)
Lemma initialize_inactive_self_zero choices phase path prefix suffix types store regs final_store final_regs identifier width clk :
 all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier) suffix = true ->
 firrtl.LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase path
 (prefix ++ @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register identifier width clk)::suffix)
 None types store regs = Some (final_store,final_regs) ->
 Store.acc identifier final_store=nseq width false /\
 Store.acc identifier final_regs=nseq width false.
Proof.
 move=> After. rewrite NutProof.LoRFInitializationFacts.LoRFInitializationFacts.initialize_regs_app.
 case Prefix:(firrtl.LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase path prefix None types store regs)
 => [[middle_store middle_regs]|]; last discriminate.
 cbn [firrtl.LoFormalCircuit.LoFormalCircuit.initialize_regs NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register rid type clock reset firrtl.LoCircuit.LoCircuit.initialization_reset].
 rewrite eqxx. move=> Run.
 have [StoreFrame RegFrame]:=NutProof.LoRFInitializationFacts.LoRFInitializationFacts.initialize_regs_frame choices phase path suffix None types _ _ _ _ _ Run After.
 split; [rewrite StoreFrame|rewrite RegFrame]; apply Store.acc_upd_eq; exact (eqxx identifier).
Qed.

(* Initial settle can evaluate input-dependent combinational logic, but its
   pending statements do not overwrite the register lane. The resetting=true
   branch returns rs0 directly and does not run the ordinary edge drivers. *)
Lemma initial_evaluation_register_zero choices phase fuel modules mi path previous inputs states
 ports statements identifier width clk decl_prefix decl_suffix :
 firrtl.LoCircuit.LoCircuit.find_module mi modules=Some (@FInmod VarOrder.T mi ports statements) ->
 statements=decl_prefix ++ @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register identifier width clk)::decl_suffix ->
 all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier) decl_suffix=true ->
 all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets identifier) (firrtl.LoCircuit.LoCircuit.pending statements)=true ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase fuel modules mi path previous inputs true=Some states ->
 exists state,firrtl.LoCircuit.LoCircuit.state_at path states=Some state /\
 Store.acc identifier (firrtl.LoCircuit.LoCircuit.current_values state)=nseq width false /\
 Store.acc identifier (firrtl.LoCircuit.LoCircuit.next_registers state)=nseq width false.
Proof.
 move=> Lookup Declaration After Outside.
 destruct fuel as [|fuel]; first discriminate.
 cbn [firrtl.LoFormalCircuit.LoFormalCircuit.eval_module]. rewrite Lookup. move=> Run.
 case Guard:(all (fun p=>firrtl.LoCircuit.LoCircuit.explicit (firrtl.LoCircuit.LoCircuit.port_type p)) ports && all firrtl.LoCircuit.LoCircuit.supported statements &&
 uniq (map firrtl.LoCircuit.LoCircuit.port_id ports ++ flatten (map firrtl.LoCircuit.LoCircuit.declared statements)) &&
 uniq (flatten (map firrtl.LoCircuit.LoCircuit.drivers statements)) && firrtl.LoCircuit.LoCircuit.valid_sample ports inputs) in Run; last discriminate.
 case Init:(firrtl.LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase path statements None
 (LoFirrtl.upd_typenv_fports (filter firrtl.LoCircuit.LoCircuit.is_input ports) (TE.empty _))
 (firrtl.LoCircuit.LoCircuit.input_store inputs) Store.empty) => [[initial_store initial_regs]|] in Run; last discriminate.
 case Settled:(firrtl.LoFormalCircuit.LoFormalCircuit.settle choices phase path modules (firrtl.LoCircuit.LoCircuit.initial_memories statements) Store.empty
 (fun child child_path child_inputs=>firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase fuel modules child child_path previous child_inputs true)
 (size(firrtl.LoCircuit.LoCircuit.pending statements)) (firrtl.LoCircuit.LoCircuit.pending statements) (map fst inputs ++ firrtl.LoCircuit.LoCircuit.reg_ids statements)
 initial_store (firrtl.LoCircuit.LoCircuit.type_env ports statements) [::]) => [[[[values types] known] children]|] in Run; last discriminate.
 case Outputs:(firrtl.LoCircuit.LoCircuit.all_known (map firrtl.LoCircuit.LoCircuit.port_id (filter (fun q=>~~ firrtl.LoCircuit.LoCircuit.is_input q) ports)) known) in Run; last discriminate.
 move: Run => [<-].
 have InitCopy:=Init. rewrite Declaration in InitCopy.
 have [InitS InitR]:=initialize_inactive_self_zero choices phase path decl_prefix decl_suffix
 (LoFirrtl.upd_typenv_fports (filter firrtl.LoCircuit.LoCircuit.is_input ports) (TE.empty _))
 (firrtl.LoCircuit.LoCircuit.input_store inputs) Store.empty initial_store initial_regs identifier width clk After InitCopy.
 eexists; split; first by cbn; rewrite eqseqE eqxx.
 split; last exact InitR.
 have Frame:Store.acc identifier values=Store.acc identifier initial_store.
 { eapply firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame; [exact Settled|exact Outside]. }
 exact (eq_trans Frame InitS).

Qed.

Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Theorem initial_rf_lanes_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true=Some states ->
 exists state,firrtl.LoCircuit.LoCircuit.state_at [::] states=Some state /\
 Store.acc (45960%num)(firrtl.LoCircuit.LoCircuit.current_values state)=nseq 64 false /\
 Store.acc (45957%num)(firrtl.LoCircuit.LoCircuit.current_values state)=nseq 64 false /\
 Store.acc (9759%num)(firrtl.LoCircuit.LoCircuit.current_values state)=nseq 64 false /\
 Store.acc (9757%num)(firrtl.LoCircuit.LoCircuit.current_values state)=nseq 64 false /\
 Store.acc (45960%num)(firrtl.LoCircuit.LoCircuit.next_registers state)=nseq 64 false /\
 Store.acc (45957%num)(firrtl.LoCircuit.LoCircuit.next_registers state)=nseq 64 false /\
 Store.acc (9759%num)(firrtl.LoCircuit.LoCircuit.next_registers state)=nseq 64 false /\
 Store.acc (9757%num)(firrtl.LoCircuit.LoCircuit.next_registers state)=nseq 64 false.
Proof.
 move=> Run.
 have [state0 [Root0 [Current0 Next0]]]:=initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states lo_module_0_ports lo_module_0_stmts
 (45960%num) 64 (8145%num) NutProof.DUTOperandRFBindings.DUTOperandRFBindings.rs1_decl_prefix NutProof.DUTOperandRFBindings.DUTOperandRFBindings.rs1_decl_suffix
 Logic.eq_refl NutProof.DUTOperandRFBindings.DUTOperandRFBindings.rs1_decl_split NutProof.DUTOperandRFBindings.DUTOperandRFBindings.rs1_decl_after NutProof.DUTOperandRFBindings.DUTOperandRFBindings.rs1_pending_frame Run.
 have [state1 [Root1 [Current1 Next1]]]:=initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states lo_module_0_ports lo_module_0_stmts
 (45957%num) 64 (8145%num) NutProof.DUTOperandRFBindings.DUTOperandRFBindings.rs2_decl_prefix NutProof.DUTOperandRFBindings.DUTOperandRFBindings.rs2_decl_suffix
 Logic.eq_refl NutProof.DUTOperandRFBindings.DUTOperandRFBindings.rs2_decl_split NutProof.DUTOperandRFBindings.DUTOperandRFBindings.rs2_decl_after NutProof.DUTOperandRFBindings.DUTOperandRFBindings.rs2_pending_frame Run.
 have [state2 [Root2 [Current2 Next2]]]:=initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states lo_module_0_ports lo_module_0_stmts
 (9759%num) 64 (8903%num) NutProof.ReferenceRFStateBindings.ReferenceRFStateBindings.x2_decl_prefix NutProof.ReferenceRFStateBindings.ReferenceRFStateBindings.x2_decl_suffix
 Logic.eq_refl NutProof.ReferenceRFStateBindings.ReferenceRFStateBindings.x2_decl_split NutProof.ReferenceRFStateBindings.ReferenceRFStateBindings.x2_no_later_decl NutProof.ReferenceRFStateBindings.ReferenceRFStateBindings.x2_pending_frame Run.
 have [state3 [Root3 [Current3 Next3]]]:=initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states lo_module_0_ports lo_module_0_stmts
 (9757%num) 64 (8903%num) NutProof.ReferenceRFStateBindings.ReferenceRFStateBindings.x3_decl_prefix NutProof.ReferenceRFStateBindings.ReferenceRFStateBindings.x3_decl_suffix
 Logic.eq_refl NutProof.ReferenceRFStateBindings.ReferenceRFStateBindings.x3_decl_split NutProof.ReferenceRFStateBindings.ReferenceRFStateBindings.x3_no_later_decl NutProof.ReferenceRFStateBindings.ReferenceRFStateBindings.x3_pending_frame Run.
 rewrite Root0 in Root1 Root2 Root3.
 have Equal1:=Some_inj Root1. have Equal2:=Some_inj Root2. have Equal3:=Some_inj Root3.
 subst state1 state2 state3.
 exists state0. repeat split; assumption.
Qed.
Print Assumptions initialize_inactive_self_zero.
Print Assumptions initial_evaluation_register_zero.
Print Assumptions initial_rf_lanes_zero.
End RFInitializationBase.
