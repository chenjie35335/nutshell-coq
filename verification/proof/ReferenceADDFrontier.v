From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel X0TypeEnvironment X0ConnectionEquations.
Module AT := X0TypeEnvironment.X0TypeEnvironment.
Module AX := X0ConnectionEquations.X0ConnectionEquations.
Module AC := LoCircuit.LoCircuit.
Definition reference_add_runtime_wires : seq (VarOrder.T * fgtyp) :=
 [::(9702%num,Fuint 64);(9704%num,Fuint 64);(9706%num,Fuint 64);(9708%num,Fuint 64);(9710%num,Fuint 64);(9712%num,Fuint 64);(9714%num,Fuint 64);(9716%num,Fuint 64);(9718%num,Fuint 64);(9720%num,Fuint 64);(9722%num,Fuint 64);(9724%num,Fuint 64);(9726%num,Fuint 64);(9728%num,Fuint 64);(9730%num,Fuint 64);(9732%num,Fuint 64);(9734%num,Fuint 64);(9736%num,Fuint 64);(9738%num,Fuint 64);(9740%num,Fuint 64);(9742%num,Fuint 64);(9744%num,Fuint 64);(9746%num,Fuint 64);(9748%num,Fuint 64);(9750%num,Fuint 64);(9752%num,Fuint 64);(9754%num,Fuint 64);(9756%num,Fuint 64);(9758%num,Fuint 64);(9760%num,Fuint 64);(9762%num,Fuint 64);(9764%num,Fuint 64)].
Lemma reference_add_runtime_initial_types : all AT.wire_initial_check reference_add_runtime_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_add_runtime_outside_full :
 all (fun kv => all (AX.type_node_outside kv.1) lo_module_0_stmts) reference_add_runtime_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_add_runtime_outside_pending :
 all (fun kv => all (AX.type_node_outside kv.1) (AC.pending lo_module_0_stmts)) reference_add_runtime_wires = true.
Proof.
 apply (@AT.all_implication (VarOrder.T * fgtyp)
   (fun kv => all (AX.type_node_outside kv.1) lo_module_0_stmts)
   (fun kv => all (AX.type_node_outside kv.1) (AC.pending lo_module_0_stmts))
   reference_add_runtime_wires); [|exact reference_add_runtime_outside_full].
 intros kv Outside. unfold AC.pending.
 exact (@AT.all_filter_preserve AC.stmt (AX.type_node_outside kv.1) _ lo_module_0_stmts Outside).
Qed.
Print Assumptions reference_add_runtime_initial_types.
Print Assumptions reference_add_runtime_outside_pending.
