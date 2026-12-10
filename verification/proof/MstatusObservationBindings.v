From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ActualSelectedNodeEquations TypeFlowCertificates NutCoreValidIfTypeTable.
Module MstatusObservationBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_21353;lo_module_0_stmt_21416;lo_module_0_stmt_21862;lo_module_0_stmt_56245;lo_module_0_stmt_56684;lo_module_0_stmt_55827;lo_module_0_stmt_55916;lo_module_0_stmt_54492;lo_module_0_stmt_55538].
Definition positions : seq nat := [::21353;21416;21862;56245;56684;55827;55916;54492;55538].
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
Definition wires : seq (VarOrder.T*fgtyp) := [::(41902%num,Fuint 64);(41655%num,Fuint 64);(8248%num,Fuint 64);(7750%num,Fuint 64);(8525%num,Fuint 64);(9838%num,Fuint 64);(8957%num,Fuint 64)].
Definition checked_wires := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with
|Some table=>all (fun item=>TE.find item.1 table == Some item.2) wires|None=>false end.
Lemma canonical_wires : checked_wires=true.
Proof. vm_compute. reflexivity. Qed.
End MstatusObservationBindings.
