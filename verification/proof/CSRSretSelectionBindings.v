From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ActualSelectedNodeEquations TypeFlowCertificates NutCoreValidIfTypeTable.
Module CSRSretSelectionBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_19120;lo_module_0_stmt_22014;lo_module_0_stmt_21969;lo_module_0_stmt_22013;lo_module_0_stmt_20091;lo_module_0_stmt_20154;lo_module_0_stmt_19723;lo_module_0_stmt_19724;lo_module_0_stmt_19725;lo_module_0_stmt_19726;lo_module_0_stmt_19727;lo_module_0_stmt_19728;lo_module_0_stmt_19729;lo_module_0_stmt_19730;lo_module_0_stmt_19731;lo_module_0_stmt_19732;lo_module_0_stmt_20204;lo_module_0_stmt_20206;lo_module_0_stmt_20187;lo_module_0_stmt_20188].
Definition positions : seq nat := [::19120;22014;21969;22013;20091;20154;19723;19724;19725;19726;19727;19728;19729;19730;19731;19732;20204;20206;20187;20188].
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
Definition fields : seq (VarOrder.T*fgtyp) := [::(41539%num,Fuint 7);(41494%num,Fuint 1);(41543%num,Fuint 1);(41496%num,Fuint 1)].
Definition checked_fields := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all(fun field=>TE.find field.1 table == Some field.2) fields | None=>false end.
Lemma canonical_fields : checked_fields=true. Proof. vm_compute. reflexivity. Qed.
End CSRSretSelectionBindings.
