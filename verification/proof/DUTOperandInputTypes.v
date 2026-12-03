From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel X0TypeEnvironment X0ConnectionEquations.
Module AT := X0TypeEnvironment.X0TypeEnvironment.
Module AX := X0ConnectionEquations.X0ConnectionEquations.
Module AC := LoCircuit.LoCircuit.
Definition dut_operand_input_runtime_wires : seq (VarOrder.T * fgtyp) :=
 [:: (41619%num,Fuint 64); (41618%num,Fuint 64); (7956%num,Fuint 64); (7955%num,Fuint 64); (7574%num,Fuint 64); (7572%num,Fuint 64)].
Lemma dut_operand_input_runtime_initial_types : all AT.wire_initial_check dut_operand_input_runtime_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_operand_input_runtime_outside_full :
 all (fun kv => all (AX.type_node_outside kv.1) lo_module_0_stmts) dut_operand_input_runtime_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_operand_input_runtime_outside_pending :
 all (fun kv => all (AX.type_node_outside kv.1) (AC.pending lo_module_0_stmts)) dut_operand_input_runtime_wires = true.
Proof.
 apply (@AT.all_implication (VarOrder.T * fgtyp)
   (fun kv => all (AX.type_node_outside kv.1) lo_module_0_stmts)
   (fun kv => all (AX.type_node_outside kv.1) (AC.pending lo_module_0_stmts))
   dut_operand_input_runtime_wires); [|exact dut_operand_input_runtime_outside_full].
 intros kv Outside. unfold AC.pending.
 exact (@AT.all_filter_preserve AC.stmt (AX.type_node_outside kv.1) _ lo_module_0_stmts Outside).
Qed.
Print Assumptions dut_operand_input_runtime_initial_types.
Print Assumptions dut_operand_input_runtime_outside_pending.
