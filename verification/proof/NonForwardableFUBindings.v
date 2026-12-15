From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion X0ConnectionEquations.
Module NonForwardableFUBindings.



(* Nine value-cone statements, plus nine nodes used only to establish the
   types of the unconstrained dependency inputs 46207 and 46203. *)
Definition positions : seq nat := [::16223;16224;16225;16226;16227;16228;16229;16230;16231;16232;16233;16234;16243;16244;16245;16246;21833;56470].
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_16223;lo_module_0_stmt_16224;lo_module_0_stmt_16225;lo_module_0_stmt_16226;lo_module_0_stmt_16227;lo_module_0_stmt_16228;lo_module_0_stmt_16229;lo_module_0_stmt_16230;lo_module_0_stmt_16231;lo_module_0_stmt_16232;lo_module_0_stmt_16233;lo_module_0_stmt_16234;lo_module_0_stmt_16243;lo_module_0_stmt_16244;lo_module_0_stmt_16245;lo_module_0_stmt_16246;lo_module_0_stmt_21833;lo_module_0_stmt_56470].
Definition wires : seq (VarOrder.T * fgtyp) := [::(7967%num,Fuint 3);(8014%num,Fuint 3);(8015%num,Fuint 3);(8021%num,Fuint 1);(8023%num,Fuint 1)].
Lemma selected_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_bounds : all (fun i => i < size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_filter : all x0_pending_filter statements = true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_types : all (fun field => TE.vtyp field.1 (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == field.2) wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma outside_full : all (fun field => all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside field.1) lo_module_0_stmts) wires = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids.
Lemma member_full st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -selected_slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_bounds Member).
Qed.
Lemma member_pending st : List.In st statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (member_full _ Member).
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_filter Member).
Qed.
Print Assumptions member_pending.
End NonForwardableFUBindings.
