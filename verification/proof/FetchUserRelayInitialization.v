From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic FetchUserRelayBindings RFInitializationBase LoRFRegisterFacts.
Module FetchUserRelayInitialization.





Lemma initial_known : (5697%num \in nut_initial_known)=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env nut_initial_known.
Lemma pending_frame :
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (5697%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent.
 move=> Target.
 exact (nut_pending_targets_disjoint_initial_known (5697%num) Target
 (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ initial_known)).
Qed.
Theorem initial_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (5697%num) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 87 false /\
 Store.acc (5697%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 87 false.
Proof.
 move=> Run.
 exact (NutProof.RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]
 (0%num) [::] [::] inputs states lo_module_0_ports lo_module_0_stmts
 (5697%num) 87 (206%num) NutProof.FetchUserRelayBindings.FetchUserRelayBindings.data_decl_prefix NutProof.FetchUserRelayBindings.FetchUserRelayBindings.data_decl_suffix
 Logic.eq_refl NutProof.FetchUserRelayBindings.FetchUserRelayBindings.data_decl_split NutProof.FetchUserRelayBindings.FetchUserRelayBindings.data_decl_after pending_frame Run).
Qed.
Print Assumptions initial_zero.
End FetchUserRelayInitialization.
