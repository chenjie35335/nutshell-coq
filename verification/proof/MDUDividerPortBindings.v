From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
Module MDUDividerPortBindings.
Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18597;lo_module_0_stmt_18598;lo_module_0_stmt_18599;lo_module_0_stmt_18600;lo_module_0_stmt_18601;lo_module_0_stmt_18637;lo_module_0_stmt_18638;lo_module_0_stmt_18639;lo_module_0_stmt_18640;lo_module_0_stmt_18641;lo_module_0_stmt_18642;lo_module_0_stmt_18643;lo_module_0_stmt_18644;lo_module_0_stmt_18645;lo_module_0_stmt_18646;lo_module_0_stmt_18647;lo_module_0_stmt_18648;lo_module_0_stmt_18649;lo_module_0_stmt_18650;lo_module_0_stmt_18651;lo_module_0_stmt_18652;lo_module_0_stmt_18653;lo_module_0_stmt_18654].
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18597;lo_module_0_stmt_18598;lo_module_0_stmt_18599;lo_module_0_stmt_18600;lo_module_0_stmt_18601;lo_module_0_stmt_18637;lo_module_0_stmt_18638;lo_module_0_stmt_18639;lo_module_0_stmt_18640;lo_module_0_stmt_18641;lo_module_0_stmt_18642;lo_module_0_stmt_18643;lo_module_0_stmt_18644;lo_module_0_stmt_18645;lo_module_0_stmt_18646;lo_module_0_stmt_18647;lo_module_0_stmt_18648;lo_module_0_stmt_18649;lo_module_0_stmt_18650;lo_module_0_stmt_18651;lo_module_0_stmt_18652;lo_module_0_stmt_18653;lo_module_0_stmt_18654;lo_module_0_stmt_18705;lo_module_0_stmt_18706;lo_module_0_stmt_18707].
Definition positions:seq nat:=[::18597;18598;18599;18600;18601;18637;18638;18639;18640;18641;18642;18643;18644;18645;18646;18647;18648;18649;18650;18651;18652;18653;18654;18705;18706;18707].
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
End MDUDividerPortBindings.
