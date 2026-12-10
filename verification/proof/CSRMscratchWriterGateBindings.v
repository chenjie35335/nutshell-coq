From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
Module CSRMscratchWriterGateBindings.
Definition flow_ref : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_29812;lo_module_0_stmt_29813;lo_module_0_stmt_29814;lo_module_0_stmt_29815;lo_module_0_stmt_29816;lo_module_0_stmt_29663;lo_module_0_stmt_29664;lo_module_0_stmt_29668;lo_module_0_stmt_29669;lo_module_0_stmt_29516;lo_module_0_stmt_29517;lo_module_0_stmt_29518;lo_module_0_stmt_29519;lo_module_0_stmt_29520;lo_module_0_stmt_29370;lo_module_0_stmt_29371;lo_module_0_stmt_29372;lo_module_0_stmt_29373;lo_module_0_stmt_29374;lo_module_0_stmt_29221;lo_module_0_stmt_29222;lo_module_0_stmt_29226;lo_module_0_stmt_29227;lo_module_0_stmt_29074;lo_module_0_stmt_29075;lo_module_0_stmt_29076;lo_module_0_stmt_29077;lo_module_0_stmt_29078].
Definition bool_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_29667;lo_module_0_stmt_29225].
Definition flow_dut : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_21643;lo_module_0_stmt_21644;lo_module_0_stmt_21645;lo_module_0_stmt_21646;lo_module_0_stmt_21672;lo_module_0_stmt_21673;lo_module_0_stmt_21674].
Definition connections : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_21402;lo_module_0_stmt_56474;lo_module_0_stmt_56531].
Definition statements : seq LoCircuit.LoCircuit.stmt := flow_ref++bool_nodes++flow_dut++connections++[::lo_module_0_stmt_20154].
Definition positions : seq nat := [::29812;29813;29814;29815;29816;29663;29664;29668;29669;29516;29517;29518;29519;29520;29370;29371;29372;29373;29374;29221;29222;29226;29227;29074;29075;29076;29077;29078;29667;29225;21643;21644;21645;21646;21672;21673;21674;21402;56474;56531;20154].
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
Lemma ref_pending st : List.In st flow_ref -> List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. move=>M. apply pending. unfold statements. apply List.in_or_app;left;exact M. Qed.
Lemma bool_pending st : List.In st bool_nodes -> List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. move=>M. apply pending. unfold statements. apply List.in_or_app;right. apply List.in_or_app;left;exact M. Qed.
Lemma dut_pending st : List.In st flow_dut -> List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. move=>M. apply pending. unfold statements. apply List.in_or_app;right. apply List.in_or_app;right. apply List.in_or_app;left;exact M. Qed.
Lemma connection_pending st : List.In st connections -> List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. move=>M. apply pending. unfold statements. apply List.in_or_app;right. apply List.in_or_app;right. apply List.in_or_app;right. apply List.in_or_app;left;exact M. Qed.
Print Assumptions pending.
End CSRMscratchWriterGateBindings.
