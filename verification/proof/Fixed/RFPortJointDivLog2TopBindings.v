From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.

From NutFixed Require Import UpdatedStatic FixedNutCoreModel.
Module RFPortJointDivLog2TopBindings.
Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18834;lo_module_0_stmt_18835;lo_module_0_stmt_18836;lo_module_0_stmt_18837;lo_module_0_stmt_18993;lo_module_0_stmt_18994;lo_module_0_stmt_18995;lo_module_0_stmt_18996;lo_module_0_stmt_18997;lo_module_0_stmt_18998;lo_module_0_stmt_18999].
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18834;lo_module_0_stmt_18835;lo_module_0_stmt_18836;lo_module_0_stmt_18837;lo_module_0_stmt_18993;lo_module_0_stmt_18994;lo_module_0_stmt_18995;lo_module_0_stmt_18996;lo_module_0_stmt_18997;lo_module_0_stmt_18998;lo_module_0_stmt_18999].
Definition positions:seq nat:=[::18834;18835;18836;18837;18993;18994;18995;18996;18997;18998;18999].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all (fun st=>match st with Snode _ _=>true|_=>false end) statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - have Y:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter_certificate Member. by destruct st;try discriminate.
Qed.
Print Assumptions pending.
End RFPortJointDivLog2TopBindings.
