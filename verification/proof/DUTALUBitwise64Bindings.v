From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require NutCoreValidIfTypeTable.
From NutProof Require Import TypeFlowCertificates.
Module DUTALUBitwise64Bindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_17007;lo_module_0_stmt_17028;lo_module_0_stmt_17034;lo_module_0_stmt_17035;lo_module_0_stmt_17045;lo_module_0_stmt_17046;lo_module_0_stmt_17047;lo_module_0_stmt_17048;lo_module_0_stmt_17049;lo_module_0_stmt_17050;lo_module_0_stmt_17051;lo_module_0_stmt_17052;lo_module_0_stmt_17053;lo_module_0_stmt_17054;lo_module_0_stmt_17055;lo_module_0_stmt_17061;lo_module_0_stmt_17066;lo_module_0_stmt_17139;lo_module_0_stmt_17349;lo_module_0_stmt_17030;lo_module_0_stmt_17010;lo_module_0_stmt_17009;lo_module_0_stmt_17011;lo_module_0_stmt_17031;lo_module_0_stmt_17032;lo_module_0_stmt_17018;lo_module_0_stmt_17015;lo_module_0_stmt_17019;lo_module_0_stmt_17013;lo_module_0_stmt_17014;lo_module_0_stmt_17012;lo_module_0_stmt_17021;lo_module_0_stmt_17023;lo_module_0_stmt_17033;lo_module_0_stmt_17036;lo_module_0_stmt_17037;lo_module_0_stmt_17038;lo_module_0_stmt_17059;lo_module_0_stmt_17056;lo_module_0_stmt_17060;lo_module_0_stmt_17128;lo_module_0_stmt_17129;lo_module_0_stmt_17130;lo_module_0_stmt_17131;lo_module_0_stmt_17134;lo_module_0_stmt_17135;lo_module_0_stmt_17136;lo_module_0_stmt_17137;lo_module_0_stmt_17138;lo_module_0_stmt_17002;lo_module_0_stmt_17003;lo_module_0_stmt_17004;lo_module_0_stmt_17000;lo_module_0_stmt_17005;lo_module_0_stmt_17006;lo_module_0_stmt_17040;lo_module_0_stmt_17042;lo_module_0_stmt_17044].
Definition positions : seq nat := [::17007;17028;17034;17035;17045;17046;17047;17048;17049;17050;17051;17052;17053;17054;17055;17061;17066;17139;17349;17030;17010;17009;17011;17031;17032;17018;17015;17019;17013;17014;17012;17021;17023;17033;17036;17037;17038;17059;17056;17060;17128;17129;17130;17131;17134;17135;17136;17137;17138;17002;17003;17004;17000;17005;17006;17040;17042;17044].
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
Definition wires : seq (VarOrder.T*fgtyp) := [::(41619%num,Fuint 64);(41618%num,Fuint 64);(41695%num,Fuint 64);(41617%num,Fuint 7);(41614%num,Fuint 39)].
Definition checked_wires := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with
 | Some table=>all (fun field=>TE.find field.1 table == Some field.2) wires | None=>false end.
Lemma canonical_wires : checked_wires=true.
Proof. vm_compute. reflexivity. Qed.
Definition type_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_17030;lo_module_0_stmt_17010;lo_module_0_stmt_17009;lo_module_0_stmt_17011;lo_module_0_stmt_17031;lo_module_0_stmt_17032;lo_module_0_stmt_17007;lo_module_0_stmt_17018;lo_module_0_stmt_17015;lo_module_0_stmt_17019;lo_module_0_stmt_17013;lo_module_0_stmt_17014;lo_module_0_stmt_17012;lo_module_0_stmt_17021;lo_module_0_stmt_17023;lo_module_0_stmt_17033;lo_module_0_stmt_17034;lo_module_0_stmt_17035;lo_module_0_stmt_17036;lo_module_0_stmt_17037;lo_module_0_stmt_17038;lo_module_0_stmt_17059;lo_module_0_stmt_17056;lo_module_0_stmt_17060;lo_module_0_stmt_17128;lo_module_0_stmt_17129;lo_module_0_stmt_17130;lo_module_0_stmt_17131;lo_module_0_stmt_17134;lo_module_0_stmt_17135;lo_module_0_stmt_17136;lo_module_0_stmt_17137;lo_module_0_stmt_17138;lo_module_0_stmt_17002;lo_module_0_stmt_17003;lo_module_0_stmt_17004;lo_module_0_stmt_17000;lo_module_0_stmt_17005;lo_module_0_stmt_17006;lo_module_0_stmt_17040;lo_module_0_stmt_17042;lo_module_0_stmt_17044;lo_module_0_stmt_17046;lo_module_0_stmt_17048;lo_module_0_stmt_17050;lo_module_0_stmt_17052;lo_module_0_stmt_17054;lo_module_0_stmt_17061;lo_module_0_stmt_17028;lo_module_0_stmt_17139;lo_module_0_stmt_17045;lo_module_0_stmt_17047;lo_module_0_stmt_17049;lo_module_0_stmt_17051;lo_module_0_stmt_17053;lo_module_0_stmt_17055;lo_module_0_stmt_17066].
Definition type_frontier := wires.
Definition targets64 : seq VarOrder.T := [::41619%num;41618%num;41695%num;45810%num;45826%num;45823%num;45829%num;45819%num;45812%num;45742%num].
Lemma certificate64 : check_type_targets targets64 (Fuint 64) (propagate_node_types type_nodes (frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets65 : seq VarOrder.T := [::45831%num;45828%num;45825%num;45822%num;45818%num;45811%num;45741%num;45568%num].
Lemma certificate65 : check_type_targets targets65 (Fuint 65) (propagate_node_types type_nodes (frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets4 : seq VarOrder.T := [::45821%num].
Lemma certificate4 : check_type_targets targets4 (Fuint 4) (propagate_node_types type_nodes (frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets1 : seq VarOrder.T := [::45832%num;45830%num;45827%num;45824%num;45820%num;45813%num;45637%num].
Lemma certificate1 : check_type_targets targets1 (Fuint 1) (propagate_node_types type_nodes (frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets7 : seq VarOrder.T := [::41617%num].
Lemma certificate7 : check_type_targets targets7 (Fuint 7) (propagate_node_types type_nodes (frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
End DUTALUBitwise64Bindings.
