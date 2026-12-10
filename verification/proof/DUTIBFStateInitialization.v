From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic DUTIBFStateBindings RFInitializationBase LoRFRegisterFacts.
Module DUTIBFStateInitialization.





Lemma initial_known : (51294%num \in nut_initial_known)=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env nut_initial_known.
Lemma pending_frame :
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (51294%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent.
 move=> Target.
 exact (nut_pending_targets_disjoint_initial_known (51294%num) Target
 (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ initial_known)).
Qed.
Theorem initial_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (51294%num) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 2 false /\
 Store.acc (51294%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 2 false.
Proof.
 move=> Run.
 exact (NutProof.RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]
 (0%num) [::] [::] inputs states lo_module_0_ports lo_module_0_stmts
 (51294%num) 2 (46572%num) NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix
 Logic.eq_refl NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after pending_frame Run).
Qed.
Print Assumptions initial_zero.
End DUTIBFStateInitialization.
