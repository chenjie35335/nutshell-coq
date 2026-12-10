From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic FetchQueueRegisterBindings RFInitializationBase LoRFRegisterFacts.
Module FetchQueueInitialization.






Lemma head_initial_known : (47263%num \in nut_initial_known)=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env nut_initial_known.
Lemma head_pending_frame :
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (47263%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent.
 move=> Target.
 exact (nut_pending_targets_disjoint_initial_known (47263%num) Target
 (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ head_initial_known)).
Qed.
Theorem head_initial_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (47263%num) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 2 false /\
 Store.acc (47263%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 2 false.
Proof.
 move=> Run.
 exact (NutProof.RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]
 (0%num) [::] [::] inputs states lo_module_0_ports lo_module_0_stmts
 (47263%num) 2 (46400%num) NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_prefix NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_suffix
 Logic.eq_refl NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_split NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_after head_pending_frame Run).
Qed.
Print Assumptions head_initial_zero.






Lemma tail_initial_known : (47261%num \in nut_initial_known)=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env nut_initial_known.
Lemma tail_pending_frame :
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (47261%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent.
 move=> Target.
 exact (nut_pending_targets_disjoint_initial_known (47261%num) Target
 (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ tail_initial_known)).
Qed.
Theorem tail_initial_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (47261%num) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 2 false /\
 Store.acc (47261%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 2 false.
Proof.
 move=> Run.
 exact (NutProof.RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]
 (0%num) [::] [::] inputs states lo_module_0_ports lo_module_0_stmts
 (47261%num) 2 (46400%num) NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_prefix NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_suffix
 Logic.eq_refl NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_split NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_after tail_pending_frame Run).
Qed.
Print Assumptions tail_initial_zero.






Lemma full_initial_known : (47259%num \in nut_initial_known)=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env nut_initial_known.
Lemma full_pending_frame :
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (47259%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent.
 move=> Target.
 exact (nut_pending_targets_disjoint_initial_known (47259%num) Target
 (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ full_initial_known)).
Qed.
Theorem full_initial_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (47259%num) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 1 false /\
 Store.acc (47259%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 1 false.
Proof.
 move=> Run.
 exact (NutProof.RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]
 (0%num) [::] [::] inputs states lo_module_0_ports lo_module_0_stmts
 (47259%num) 1 (46400%num) NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_prefix NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_suffix
 Logic.eq_refl NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_split NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_after full_pending_frame Run).
Qed.
Print Assumptions full_initial_zero.
End FetchQueueInitialization.
