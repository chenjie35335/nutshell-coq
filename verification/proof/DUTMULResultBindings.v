From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require NutCoreValidIfTypeTable.
From NutProof Require Import TypeFlowCertificates.
Module DUTMULResultBindings.

Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_18596;lo_module_0_stmt_18601;lo_module_0_stmt_18658;lo_module_0_stmt_18659;lo_module_0_stmt_18660;lo_module_0_stmt_18661;lo_module_0_stmt_18662;lo_module_0_stmt_18664;lo_module_0_stmt_18665;lo_module_0_stmt_18666;lo_module_0_stmt_18667;lo_module_0_stmt_18668;lo_module_0_stmt_18671;lo_module_0_stmt_18672;lo_module_0_stmt_18673;lo_module_0_stmt_18159;lo_module_0_stmt_18173;lo_module_0_stmt_18693].
Definition positions : seq nat := [::18596;18601;18658;18659;18660;18661;18662;18664;18665;18666;18667;18668;18671;18672;18673;18159;18173;18693].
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
   + move=> i Index. exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter_certificate Member).
Qed.
Print Assumptions pending.
Definition wires : seq(VarOrder.T*fgtyp):=[::(41547%num,Fuint 7);(41693%num,Fuint 64);(44441%num,Fuint 130);(44896%num,Fsint 130)].
Definition checked_wires := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with
 | Some table=>all (fun field=>TE.find field.1 table == Some field.2) wires | None=>false end.
Lemma canonical_wires : checked_wires=true.
Proof. vm_compute. reflexivity. Qed.
Definition type_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_18596;lo_module_0_stmt_18601;lo_module_0_stmt_18658;lo_module_0_stmt_18659;lo_module_0_stmt_18660;lo_module_0_stmt_18661;lo_module_0_stmt_18662;lo_module_0_stmt_18664;lo_module_0_stmt_18665;lo_module_0_stmt_18666;lo_module_0_stmt_18667;lo_module_0_stmt_18668;lo_module_0_stmt_18671;lo_module_0_stmt_18672;lo_module_0_stmt_18673;lo_module_0_stmt_18159].
Definition type_frontier := wires.
Definition targets64:seq VarOrder.T:=[::44439%num;44438%num;44432%num;44435%num;44434%num;44433%num;44425%num;44426%num;44406%num].
Lemma certificate64:check_type_targets targets64(Fuint 64)(propagate_node_types type_nodes(frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets1:seq VarOrder.T:=[::44382%num;44427%num;44440%num].
Lemma certificate1:check_type_targets targets1(Fuint 1)(propagate_node_types type_nodes(frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets7:seq VarOrder.T:=[::41547%num].
Lemma certificate7:check_type_targets targets7(Fuint 7)(propagate_node_types type_nodes(frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
End DUTMULResultBindings.
