From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ActualSelectedNodeEquations TypeFlowCertificates NutCoreValidIfTypeTable.
Module ReferenceSretPermissionBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_22796;lo_module_0_stmt_22885;lo_module_0_stmt_29959;lo_module_0_stmt_29960;lo_module_0_stmt_29961;lo_module_0_stmt_29962;lo_module_0_stmt_29963;lo_module_0_stmt_29964;lo_module_0_stmt_29965;lo_module_0_stmt_29966;lo_module_0_stmt_29967].
Definition positions : seq nat := [::22796;22885;29959;29960;29961;29962;29963;29964;29965;29966;29967].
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
Definition fields : seq (VarOrder.T*fgtyp) := [::(9626%num,Fuint 2);(9688%num,Fuint 64)].
Definition checked_fields := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all(fun field=>TE.find field.1 table == Some field.2) fields | None=>false end.
Lemma canonical_fields : checked_fields=true. Proof. vm_compute. reflexivity. Qed.
End ReferenceSretPermissionBindings.
