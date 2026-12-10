From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
Module MscratchReadWriteAddressBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_19120;lo_module_0_stmt_19301;lo_module_0_stmt_19307;lo_module_0_stmt_19308;lo_module_0_stmt_19309;lo_module_0_stmt_19310;lo_module_0_stmt_19311;lo_module_0_stmt_19312;lo_module_0_stmt_19313;lo_module_0_stmt_19314;lo_module_0_stmt_19315;lo_module_0_stmt_19329;lo_module_0_stmt_19330;lo_module_0_stmt_19566;lo_module_0_stmt_19567].
Definition positions : seq nat := [::19120;19301;19307;19308;19309;19310;19311;19312;19313;19314;19315;19329;19330;19566;19567].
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
   + move=> i Index. exact (OX_N.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (OX_N.all_list_member _ _ _ _ filter_certificate Member).
Qed.
Print Assumptions pending.
End MscratchReadWriteAddressBindings.
