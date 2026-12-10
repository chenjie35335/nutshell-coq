From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic ReferenceX0Bindings RFInitializationBase LoRFRegisterFacts.
Module ReferenceX0DirectInitialization.





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env nut_initial_known.
Lemma pending_frame :
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (9763%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent.
 move=> Target.
 exact (nut_pending_targets_disjoint_initial_known (9763%num) Target
 (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ NutProof.ReferenceX0Bindings.ReferenceX0Bindings.initial_known)).
Qed.
Theorem initial_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (9763%num) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 64 false /\
 Store.acc (9763%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 64 false.
Proof.
 move=> Run.
 exact (NutProof.RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]
 (0%num) [::] [::] inputs states lo_module_0_ports lo_module_0_stmts
 (9763%num) 64 (8903%num) NutProof.ReferenceX0Bindings.ReferenceX0Bindings.declaration_prefix NutProof.ReferenceX0Bindings.ReferenceX0Bindings.declaration_suffix
 Logic.eq_refl NutProof.ReferenceX0Bindings.ReferenceX0Bindings.declaration_split NutProof.ReferenceX0Bindings.ReferenceX0Bindings.declaration_after pending_frame Run).
Qed.
Print Assumptions initial_zero.
End ReferenceX0DirectInitialization.
