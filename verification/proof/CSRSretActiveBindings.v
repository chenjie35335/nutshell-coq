From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ActualSelectedNodeEquations TypeFlowCertificates NutCoreValidIfTypeTable.
Module CSRSretActiveBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_21643;lo_module_0_stmt_21644;lo_module_0_stmt_21645;lo_module_0_stmt_21646;lo_module_0_stmt_21672;lo_module_0_stmt_21969;lo_module_0_stmt_21708;lo_module_0_stmt_21759;lo_module_0_stmt_56112;lo_module_0_stmt_56474].
Definition positions : seq nat := [::21643;21644;21645;21646;21672;21969;21708;21759;56112;56474].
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
Definition fields : seq (VarOrder.T*fgtyp) := [::(7967%num,Fuint 3);(8009%num,Fuint 1);(7951%num,Fuint 1);(41543%num,Fuint 1)].
Definition checked_fields := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all(fun field=>TE.find field.1 table == Some field.2) fields | None=>false end.
Lemma canonical_fields : checked_fields=true. Proof. vm_compute. reflexivity. Qed.
End CSRSretActiveBindings.
