From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
Module DUTDividerOutputBindings.
Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18201;lo_module_0_stmt_18576;lo_module_0_stmt_18577;lo_module_0_stmt_18578;lo_module_0_stmt_18579;lo_module_0_stmt_18580;lo_module_0_stmt_18581;lo_module_0_stmt_18582;lo_module_0_stmt_18583].
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18201;lo_module_0_stmt_18576;lo_module_0_stmt_18577;lo_module_0_stmt_18578;lo_module_0_stmt_18579;lo_module_0_stmt_18580;lo_module_0_stmt_18581;lo_module_0_stmt_18582;lo_module_0_stmt_18583;lo_module_0_stmt_18588].
Definition positions:seq nat:=[::18201;18576;18577;18578;18579;18580;18581;18582;18583;18588].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter_certificate Member).
Qed.
Print Assumptions pending.
End DUTDividerOutputBindings.
