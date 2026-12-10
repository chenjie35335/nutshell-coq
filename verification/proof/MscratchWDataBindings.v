From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
Module MscratchWDataBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_19121;lo_module_0_stmt_19122;lo_module_0_stmt_19271;lo_module_0_stmt_19272;lo_module_0_stmt_19273;lo_module_0_stmt_19274;lo_module_0_stmt_19275;lo_module_0_stmt_19276;lo_module_0_stmt_19277;lo_module_0_stmt_19278;lo_module_0_stmt_19279;lo_module_0_stmt_19280;lo_module_0_stmt_19281;lo_module_0_stmt_19282;lo_module_0_stmt_19283;lo_module_0_stmt_19284;lo_module_0_stmt_19285;lo_module_0_stmt_19286;lo_module_0_stmt_19287;lo_module_0_stmt_19288;lo_module_0_stmt_19289;lo_module_0_stmt_19290;lo_module_0_stmt_19291;lo_module_0_stmt_19292;lo_module_0_stmt_19293;lo_module_0_stmt_19294;lo_module_0_stmt_19295;lo_module_0_stmt_21970;lo_module_0_stmt_21972].
Definition positions : seq nat := [::19121;19122;19271;19272;19273;19274;19275;19276;19277;19278;19279;19280;19281;19282;19283;19284;19285;19286;19287;19288;19289;19290;19291;19292;19293;19294;19295;21970;21972].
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
End MscratchWDataBindings.
