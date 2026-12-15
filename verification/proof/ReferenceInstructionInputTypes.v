From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel X0TypeEnvironment X0ConnectionEquations.



Definition reference_instruction_input_runtime_wires : seq (VarOrder.T * fgtyp) :=
 [:: (9773%num,Fuint 32); (8901%num,Fuint 32); (8602%num,Fuint 32)].
Lemma reference_instruction_input_runtime_initial_types : all NutProof.X0TypeEnvironment.X0TypeEnvironment.wire_initial_check reference_instruction_input_runtime_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_instruction_input_runtime_outside_full :
 all (fun kv => all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) reference_instruction_input_runtime_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_instruction_input_runtime_outside_pending :
 all (fun kv => all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts)) reference_instruction_input_runtime_wires = true.
Proof.
 apply (@NutProof.X0TypeEnvironment.X0TypeEnvironment.all_implication (VarOrder.T * fgtyp)
   (fun kv => all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts)
   (fun kv => all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts))
   reference_instruction_input_runtime_wires); [|exact reference_instruction_input_runtime_outside_full].
 intros kv Outside. unfold firrtl.LoCircuit.LoCircuit.pending.
 exact (@NutProof.X0TypeEnvironment.X0TypeEnvironment.all_filter_preserve firrtl.LoCircuit.LoCircuit.stmt (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) _ lo_module_0_stmts Outside).
Qed.
Print Assumptions reference_instruction_input_runtime_initial_types.
Print Assumptions reference_instruction_input_runtime_outside_pending.
