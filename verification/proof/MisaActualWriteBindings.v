From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ActualSelectedNodeEquations TypeFlowCertificates NutCoreValidIfTypeTable.
Module MisaActualWriteBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_18941;lo_module_0_stmt_18942;lo_module_0_stmt_18943;lo_module_0_stmt_18944;lo_module_0_stmt_18945;lo_module_0_stmt_18946;lo_module_0_stmt_18947;lo_module_0_stmt_18948;lo_module_0_stmt_18949;lo_module_0_stmt_18950;lo_module_0_stmt_18951;lo_module_0_stmt_18952;lo_module_0_stmt_18953;lo_module_0_stmt_18954;lo_module_0_stmt_19074;lo_module_0_stmt_19473;lo_module_0_stmt_19474;lo_module_0_stmt_19475;lo_module_0_stmt_19476;lo_module_0_stmt_19477;lo_module_0_stmt_19478;lo_module_0_stmt_19479].
Definition positions : seq nat := [::18941;18942;18943;18944;18945;18946;18947;18948;18949;18950;18951;18952;18953;18954;19074;19473;19474;19475;19476;19477;19478;19479].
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
Lemma source_nodes : all ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node statements=true.
Proof. vm_compute. reflexivity. Qed.
Definition frontier : seq (VarOrder.T*fgtyp) := [::(43706%num,Fuint 64);(41911%num,Fuint 64);(43804%num,Fuint 1)].
Definition targets64 : seq VarOrder.T := [::(41986%num);(43907%num);(43905%num);(43906%num);(43904%num);(43902%num);(41985%num)].
Lemma cert64 : TypeFlowCertificates.check_type_targets targets64 (Fuint 64)
 (TypeFlowCertificates.propagate_node_types statements (TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition checked_register := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with
|Some table=>TE.find (41911%num) table == Some (Fuint 64)|None=>false end.
Lemma canonical_register : checked_register=true.
Proof. vm_compute. reflexivity. Qed.
End MisaActualWriteBindings.
