From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
Module CSRExceptionVectorBindings.
Definition nodes:seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_20133;lo_module_0_stmt_20134;lo_module_0_stmt_20130;lo_module_0_stmt_20131;lo_module_0_stmt_20135;lo_module_0_stmt_20125;lo_module_0_stmt_20126;lo_module_0_stmt_20127;lo_module_0_stmt_20122;lo_module_0_stmt_20123;lo_module_0_stmt_20124;lo_module_0_stmt_20128;lo_module_0_stmt_20136;lo_module_0_stmt_20117;lo_module_0_stmt_20118;lo_module_0_stmt_20119;lo_module_0_stmt_20114;lo_module_0_stmt_20115;lo_module_0_stmt_20116;lo_module_0_stmt_20120;lo_module_0_stmt_20110;lo_module_0_stmt_20111;lo_module_0_stmt_20112;lo_module_0_stmt_20107;lo_module_0_stmt_20108;lo_module_0_stmt_20109;lo_module_0_stmt_20113;lo_module_0_stmt_20121;lo_module_0_stmt_20137;lo_module_0_stmt_20149;lo_module_0_stmt_20148;lo_module_0_stmt_20150;lo_module_0_stmt_20146;lo_module_0_stmt_20145;lo_module_0_stmt_20147;lo_module_0_stmt_20151;lo_module_0_stmt_20142;lo_module_0_stmt_20141;lo_module_0_stmt_20143;lo_module_0_stmt_20139;lo_module_0_stmt_20138;lo_module_0_stmt_20140;lo_module_0_stmt_20144;lo_module_0_stmt_20152;lo_module_0_stmt_20153].
Definition statements:seq LoCircuit.LoCircuit.stmt := nodes++[::lo_module_0_stmt_17773;lo_module_0_stmt_17772].
Definition positions:seq nat := [::20133;20134;20130;20131;20135;20125;20126;20127;20122;20123;20124;20128;20136;20117;20118;20119;20114;20115;20116;20120;20110;20111;20112;20107;20108;20109;20113;20121;20137;20149;20148;20150;20146;20145;20147;20151;20142;20141;20143;20139;20138;20140;20144;20152;20153;17773;17772].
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
Lemma node_pending st : List.In st nodes -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. move=>Member. apply pending. apply List.in_or_app;left;exact Member. Qed.
Lemma node_tags : all(fun st=>match st with Snode _ _=>true|_=>false end)nodes=true.
Proof. reflexivity. Qed.
Print Assumptions pending.
End CSRExceptionVectorBindings.
