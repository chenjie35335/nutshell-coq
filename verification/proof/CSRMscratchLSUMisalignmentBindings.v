From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership ActualFlatEdgeView ActualRegisterLane NutCoreValidIfTypeTable TypeFlowCertificates.
Module CSRMscratchLSUMisalignmentBindings.
Definition statements :seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_17713;lo_module_0_stmt_17716;lo_module_0_stmt_17719;lo_module_0_stmt_17721;lo_module_0_stmt_17723;lo_module_0_stmt_17772;lo_module_0_stmt_17773;lo_module_0_stmt_17712;lo_module_0_stmt_17713;lo_module_0_stmt_17715;lo_module_0_stmt_17716;lo_module_0_stmt_17718;lo_module_0_stmt_17719;lo_module_0_stmt_17470;lo_module_0_stmt_17471;lo_module_0_stmt_17714;lo_module_0_stmt_17720;lo_module_0_stmt_17721;lo_module_0_stmt_17722;lo_module_0_stmt_17723].
Definition positions :seq nat := [::17713;17716;17719;17721;17723;17772;17773;17712;17713;17715;17716;17718;17719;17470;17471;17714;17720;17721;17722;17723].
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
Definition fields:seq(VarOrder.T*fgtyp) := [::((44959%num),Fuint 1);((45301%num),Fuint 1);((45300%num),Fuint 1);((45299%num),Fuint 1);((45297%num),Fuint 1);((45296%num),Fuint 1);((45248%num),Fuint 1);((45293%num),Fuint 1);((45291%num),Fuint 1);((45290%num),Fuint 1);((45247%num),Fuint 1);((44972%num),Fuint 1);((44971%num),Fuint 1)].
Definition frontier:seq(VarOrder.T*fgtyp):=[::(44959%num,Fuint 1);(44941%num,Fuint 1);(44971%num,Fuint 1);(44972%num,Fuint 1)].
Definition checked_types := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all(fun field=>TE.find field.1 table==Some field.2)frontier|None=>false end.
Lemma canonical_types:checked_types=true.
Proof. vm_compute. reflexivity. Qed.
Definition type_nodes:seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_17712;lo_module_0_stmt_17713;lo_module_0_stmt_17715;lo_module_0_stmt_17716;lo_module_0_stmt_17718;lo_module_0_stmt_17719;lo_module_0_stmt_17470;lo_module_0_stmt_17471;lo_module_0_stmt_17714;lo_module_0_stmt_17720;lo_module_0_stmt_17721;lo_module_0_stmt_17722;lo_module_0_stmt_17723].
Lemma type_tags:all(fun st=>match st with Snode _ _=>true|_=>false end)type_nodes=true.
Proof. reflexivity. Qed.
Lemma type_pending st:List.In st type_nodes ->List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. apply pending.
 unfold type_nodes in Member. unfold statements. cbn[List.In]in Member|-*. tauto.
Qed.
Lemma type_certificate : TypeFlowCertificates.check_type_targets (map fst fields)(Fuint 1)
 (TypeFlowCertificates.propagate_node_types type_nodes (TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions pending.
Print Assumptions canonical_types.
End CSRMscratchLSUMisalignmentBindings.
