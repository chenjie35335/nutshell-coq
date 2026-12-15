From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require NutCoreValidIfTypeTable.
From NutProof Require Import TypeFlowCertificates.
Module DUTMULInputLookupBindings.

Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_18602;lo_module_0_stmt_18603;lo_module_0_stmt_18604;lo_module_0_stmt_18605;lo_module_0_stmt_18606;lo_module_0_stmt_18607;lo_module_0_stmt_18608;lo_module_0_stmt_18609;lo_module_0_stmt_18610;lo_module_0_stmt_18611;lo_module_0_stmt_18612;lo_module_0_stmt_18613;lo_module_0_stmt_18614;lo_module_0_stmt_18615;lo_module_0_stmt_18616;lo_module_0_stmt_18617;lo_module_0_stmt_18618;lo_module_0_stmt_18619;lo_module_0_stmt_18620;lo_module_0_stmt_18621;lo_module_0_stmt_18622;lo_module_0_stmt_18623;lo_module_0_stmt_18624;lo_module_0_stmt_18625;lo_module_0_stmt_18626;lo_module_0_stmt_18627;lo_module_0_stmt_18628;lo_module_0_stmt_18629;lo_module_0_stmt_18630;lo_module_0_stmt_18631;lo_module_0_stmt_18632;lo_module_0_stmt_18633;lo_module_0_stmt_18634;lo_module_0_stmt_18635;lo_module_0_stmt_18636;lo_module_0_stmt_18689;lo_module_0_stmt_18690;lo_module_0_stmt_18698;lo_module_0_stmt_18699].
Definition positions : seq nat := [::18602;18603;18604;18605;18606;18607;18608;18609;18610;18611;18612;18613;18614;18615;18616;18617;18618;18619;18620;18621;18622;18623;18624;18625;18626;18627;18628;18629;18630;18631;18632;18633;18634;18635;18636;18689;18690;18698;18699].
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
Definition wires : seq(VarOrder.T*fgtyp):=[::(41547%num,Fuint 7);(41549%num,Fuint 64);(41548%num,Fuint 64);(44400%num,Fuint 65);(44398%num,Fuint 65)].
Definition checked_wires := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with
 | Some table=>all (fun field=>TE.find field.1 table == Some field.2) wires | None=>false end.
Lemma canonical_wires : checked_wires=true.
Proof. vm_compute. reflexivity. Qed.
Definition type_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_18602;lo_module_0_stmt_18603;lo_module_0_stmt_18604;lo_module_0_stmt_18605;lo_module_0_stmt_18606;lo_module_0_stmt_18607;lo_module_0_stmt_18608;lo_module_0_stmt_18609;lo_module_0_stmt_18610;lo_module_0_stmt_18611;lo_module_0_stmt_18612;lo_module_0_stmt_18613;lo_module_0_stmt_18614;lo_module_0_stmt_18615;lo_module_0_stmt_18616;lo_module_0_stmt_18617;lo_module_0_stmt_18618;lo_module_0_stmt_18619;lo_module_0_stmt_18620;lo_module_0_stmt_18621;lo_module_0_stmt_18622;lo_module_0_stmt_18623;lo_module_0_stmt_18624;lo_module_0_stmt_18625;lo_module_0_stmt_18626;lo_module_0_stmt_18627;lo_module_0_stmt_18628;lo_module_0_stmt_18629;lo_module_0_stmt_18630;lo_module_0_stmt_18631;lo_module_0_stmt_18632;lo_module_0_stmt_18633;lo_module_0_stmt_18634;lo_module_0_stmt_18635;lo_module_0_stmt_18636;lo_module_0_stmt_18689;lo_module_0_stmt_18690].
Definition type_frontier := wires.
Definition targets65:seq VarOrder.T:=[::44488%num;44486%num;44484%num;44482%num;44481%num;44480%num;44478%num;44476%num;44479%num;44477%num;44411%num;44472%num;44470%num;44468%num;44466%num;44465%num;44464%num;44462%num;44460%num;44463%num;44461%num;44410%num;44399%num;44397%num].
Lemma certificate65:check_type_targets targets65(Fuint 65)(propagate_node_types type_nodes(frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets1:seq VarOrder.T:=[::44489%num;44487%num;44485%num;44483%num;44473%num;44471%num;44469%num;44467%num].
Lemma certificate1:check_type_targets targets1(Fuint 1)(propagate_node_types type_nodes(frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets7:seq VarOrder.T:=[::41547%num].
Lemma certificate7:check_type_targets targets7(Fuint 7)(propagate_node_types type_nodes(frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
End DUTMULInputLookupBindings.
