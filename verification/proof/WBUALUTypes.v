From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel X0TypeEnvironment X0ConnectionEquations.



Definition wbu_alu_runtime_wires : seq (VarOrder.T * fgtyp) :=
 [:: (7879%num,Fuint 3);(7863%num,Fuint 64);(7862%num,Fuint 64);(7861%num,Fuint 64);(7860%num,Fuint 64);(7859%num,Fuint 64);(8024%num,Fuint 64);(8025%num,Fuint 64);(7452%num,Fuint 64)].
Lemma wbu_alu_runtime_initial_types : all NutProof.X0TypeEnvironment.X0TypeEnvironment.wire_initial_check wbu_alu_runtime_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma wbu_alu_runtime_outside_full :
 all (fun kv => all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) wbu_alu_runtime_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma wbu_alu_runtime_outside_pending :
 all (fun kv => all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts)) wbu_alu_runtime_wires = true.
Proof.
 apply (@NutProof.X0TypeEnvironment.X0TypeEnvironment.all_implication (VarOrder.T * fgtyp)
   (fun kv => all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts)
   (fun kv => all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts))
   wbu_alu_runtime_wires); [|exact wbu_alu_runtime_outside_full].
 intros kv Outside. unfold firrtl.LoCircuit.LoCircuit.pending.
 exact (@NutProof.X0TypeEnvironment.X0TypeEnvironment.all_filter_preserve firrtl.LoCircuit.LoCircuit.stmt (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) _ lo_module_0_stmts Outside).
Qed.
Print Assumptions wbu_alu_runtime_initial_types.
Print Assumptions wbu_alu_runtime_outside_pending.
