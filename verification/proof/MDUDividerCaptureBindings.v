From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
Module MDUDividerCaptureBindings.
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18198;lo_module_0_stmt_18202;lo_module_0_stmt_18203;lo_module_0_stmt_18204;lo_module_0_stmt_18205;lo_module_0_stmt_18206;lo_module_0_stmt_18207;lo_module_0_stmt_18208;lo_module_0_stmt_18209;lo_module_0_stmt_18210;lo_module_0_stmt_18211;lo_module_0_stmt_18213;lo_module_0_stmt_18214;lo_module_0_stmt_18215;lo_module_0_stmt_18216;lo_module_0_stmt_18218;lo_module_0_stmt_18220;lo_module_0_stmt_18221;lo_module_0_stmt_18223].
Definition positions:seq nat:=[::18198;18202;18203;18204;18205;18206;18207;18208;18209;18210;18211;18213;18214;18215;18216;18218;18220;18221;18223].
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
End MDUDividerCaptureBindings.
