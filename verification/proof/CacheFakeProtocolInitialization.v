From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic CacheFakeProtocolBindings RFInitializationBase LoRFRegisterFacts.
Module CacheFakeProtocolInitialization.






Lemma state_initial_known : (5591%num \in nut_initial_known)=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env nut_initial_known.
Lemma state_pending_frame :
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (5591%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent.
 move=> Target.
 exact (nut_pending_targets_disjoint_initial_known (5591%num) Target
 (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ state_initial_known)).
Qed.
Theorem state_initial_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (5591%num) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 3 false /\
 Store.acc (5591%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 3 false.
Proof.
 move=> Run.
 exact (NutProof.RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]
 (0%num) [::] [::] inputs states lo_module_0_ports lo_module_0_stmts
 (5591%num) 3 (158%num) NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_prefix NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_suffix
 Logic.eq_refl NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_split NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_after state_pending_frame Run).
Qed.
Print Assumptions state_initial_zero.






Lemma mmio_initial_known : (5589%num \in nut_initial_known)=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env nut_initial_known.
Lemma mmio_pending_frame :
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (5589%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent.
 move=> Target.
 exact (nut_pending_targets_disjoint_initial_known (5589%num) Target
 (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ mmio_initial_known)).
Qed.
Theorem mmio_initial_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (5589%num) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 1 false /\
 Store.acc (5589%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 1 false.
Proof.
 move=> Run.
 exact (NutProof.RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]
 (0%num) [::] [::] inputs states lo_module_0_ports lo_module_0_stmts
 (5589%num) 1 (158%num) NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.mmio_decl_prefix NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.mmio_decl_suffix
 Logic.eq_refl NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.mmio_decl_split NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.mmio_decl_after mmio_pending_frame Run).
Qed.
Print Assumptions mmio_initial_zero.






Lemma need_initial_known : (5587%num \in nut_initial_known)=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env nut_initial_known.
Lemma need_pending_frame :
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (5587%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent.
 move=> Target.
 exact (nut_pending_targets_disjoint_initial_known (5587%num) Target
 (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ need_initial_known)).
Qed.
Theorem need_initial_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (5587%num) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 1 false /\
 Store.acc (5587%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 1 false.
Proof.
 move=> Run.
 exact (NutProof.RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]
 (0%num) [::] [::] inputs states lo_module_0_ports lo_module_0_stmts
 (5587%num) 1 (158%num) NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.need_decl_prefix NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.need_decl_suffix
 Logic.eq_refl NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.need_decl_split NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.need_decl_after need_pending_frame Run).
Qed.
Print Assumptions need_initial_zero.






Lemma already_initial_known : (5585%num \in nut_initial_known)=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env nut_initial_known.
Lemma already_pending_frame :
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (5585%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent.
 move=> Target.
 exact (nut_pending_targets_disjoint_initial_known (5585%num) Target
 (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ already_initial_known)).
Qed.
Theorem already_initial_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (5585%num) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 1 false /\
 Store.acc (5585%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 1 false.
Proof.
 move=> Run.
 exact (NutProof.RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]
 (0%num) [::] [::] inputs states lo_module_0_ports lo_module_0_stmts
 (5585%num) 1 (158%num) NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_prefix NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_suffix
 Logic.eq_refl NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_split NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_after already_pending_frame Run).
Qed.
Print Assumptions already_initial_zero.
End CacheFakeProtocolInitialization.
