(* Metadata bundle: fields0..11 are real intrVec11..0; fields12..15 retain exceptionVec3..0 as unused spare lanes. Transport uses the original SAME queue origin/EXFunctionHistory, never a new alignment map. *)
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
Module InterruptPayloadIssueAliasesBindings.
Definition statements:seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_16614;lo_module_0_stmt_16613;lo_module_0_stmt_16612;lo_module_0_stmt_16611;lo_module_0_stmt_16610;lo_module_0_stmt_16609;lo_module_0_stmt_16608;lo_module_0_stmt_16607;lo_module_0_stmt_16606;lo_module_0_stmt_16605;lo_module_0_stmt_16604;lo_module_0_stmt_16603;lo_module_0_stmt_16590;lo_module_0_stmt_16589;lo_module_0_stmt_16588;lo_module_0_stmt_16587].
Definition positions:seq nat := [::16614;16613;16612;16611;16610;16609;16608;16607;16606;16605;16604;16603;16590;16589;16588;16587].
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
End InterruptPayloadIssueAliasesBindings.
