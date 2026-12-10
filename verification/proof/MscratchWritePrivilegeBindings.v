From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require TypeFlowCertificates ActualSelectedNodeEquations.
Module MscratchWritePrivilegeBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_19120;lo_module_0_stmt_19301;lo_module_0_stmt_19307;lo_module_0_stmt_19308;lo_module_0_stmt_19309;lo_module_0_stmt_19310;lo_module_0_stmt_19311;lo_module_0_stmt_19312;lo_module_0_stmt_19313;lo_module_0_stmt_19314;lo_module_0_stmt_19315;lo_module_0_stmt_19316;lo_module_0_stmt_19317;lo_module_0_stmt_19318;lo_module_0_stmt_19319;lo_module_0_stmt_19320;lo_module_0_stmt_19321;lo_module_0_stmt_19322;lo_module_0_stmt_19323;lo_module_0_stmt_19324;lo_module_0_stmt_19325;lo_module_0_stmt_19326;lo_module_0_stmt_19327;lo_module_0_stmt_19328;lo_module_0_stmt_19329;lo_module_0_stmt_19330;lo_module_0_stmt_19566;lo_module_0_stmt_19567].
Definition positions : seq nat := [::19120;19301;19307;19308;19309;19310;19311;19312;19313;19314;19315;19316;19317;19318;19319;19320;19321;19322;19323;19324;19325;19326;19327;19328;19329;19330;19566;19567].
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
Definition frontier : seq (VarOrder.T*fgtyp) := [::(41543%num,Fuint 1);(41960%num,Fuint 2)].
Definition targets1 : seq VarOrder.T := [::(44047%num);(44046%num);(44043%num);(44045%num);(44042%num);(44044%num);(44041%num);(44040%num);(44039%num);(43314%num);(44028%num);(44037%num);(44036%num);(44035%num);(44034%num);(44031%num);(44032%num);(44030%num);(44029%num);(44027%num);(43316%num);(44026%num);(43804%num);(43839%num);(43834%num);(41543%num)].
Lemma cert1 : TypeFlowCertificates.check_type_targets targets1 (Fuint 1)
 (TypeFlowCertificates.propagate_node_types statements (TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets2 : seq VarOrder.T := [::(44038%num);(44033%num);(41960%num)].
Lemma cert2 : TypeFlowCertificates.check_type_targets targets2 (Fuint 2)
 (TypeFlowCertificates.propagate_node_types statements (TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets12 : seq VarOrder.T := [::(43683%num)].
Lemma cert12 : TypeFlowCertificates.check_type_targets targets12 (Fuint 12)
 (TypeFlowCertificates.propagate_node_types statements (TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
End MscratchWritePrivilegeBindings.
