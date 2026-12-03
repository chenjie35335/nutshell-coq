From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel X0TypeEnvironment X0ConnectionEquations.
Module AT := X0TypeEnvironment.X0TypeEnvironment.
Module AX := X0ConnectionEquations.X0ConnectionEquations.
Module AC := LoCircuit.LoCircuit.
Definition add64_output_wires : seq (VarOrder.T * fgtyp) :=
 [:: (41695%num,Fuint 64)].
Lemma add64_output_initial_types : all AT.wire_initial_check add64_output_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma add64_output_outside_full :
 all (fun kv => all (AX.type_node_outside kv.1) lo_module_0_stmts) add64_output_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma add64_output_outside_pending :
 all (fun kv => all (AX.type_node_outside kv.1) (AC.pending lo_module_0_stmts)) add64_output_wires = true.
Proof.
 apply (@AT.all_implication (VarOrder.T * fgtyp)
   (fun kv => all (AX.type_node_outside kv.1) lo_module_0_stmts)
   (fun kv => all (AX.type_node_outside kv.1) (AC.pending lo_module_0_stmts))
   add64_output_wires); [|exact add64_output_outside_full].
 intros kv Outside. unfold AC.pending.
 exact (@AT.all_filter_preserve AC.stmt (AX.type_node_outside kv.1) _ lo_module_0_stmts Outside).
Qed.
Print Assumptions add64_output_initial_types.
Print Assumptions add64_output_outside_pending.
