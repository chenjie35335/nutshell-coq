From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
Module CSRRetainedPageFaultCancelBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_59738;lo_module_0_stmt_59903;lo_module_0_stmt_59904;lo_module_0_stmt_59905;lo_module_0_stmt_59908;lo_module_0_stmt_59939;lo_module_0_stmt_59942;lo_module_0_stmt_59949;lo_module_0_stmt_60060;lo_module_0_stmt_60084;lo_module_0_stmt_60092;lo_module_0_stmt_60102;lo_module_0_stmt_60116;lo_module_0_stmt_61559;lo_module_0_stmt_65066].
Definition positions : seq nat := [::59738;59903;59904;59905;59908;59939;59942;59949;60060;60084;60092;60102;60116;61559;65066].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Lemma free_bodies:all(fun st=>match st with Snode _ body|Sfcnct _ body=>LoFormalExpr.LoFormalExpr.invalid_free body|_=>false end)statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter_certificate Member).
Qed.
Print Assumptions pending.
End CSRRetainedPageFaultCancelBindings.
