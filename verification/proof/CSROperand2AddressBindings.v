From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ActualSelectedNodeEquations TypeFlowCertificates NutCoreValidIfTypeTable.
From NutProof Require NutCoreValidIfTypeTable.
Module CSROperand2AddressBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_56528;lo_module_0_stmt_21630;lo_module_0_stmt_21971;lo_module_0_stmt_19120].
Definition positions : seq nat := [::56528;21630;21971;19120].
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
Definition wires : seq (VarOrder.T*fgtyp) := [::(7955%num,Fuint 64);(41540%num,Fuint 64)].
Definition checked_wires := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all(fun field=>TE.find field.1 table == Some field.2) wires | None=>false end.
Lemma canonical_wires : checked_wires=true. Proof. vm_compute. reflexivity. Qed.
End CSROperand2AddressBindings.
