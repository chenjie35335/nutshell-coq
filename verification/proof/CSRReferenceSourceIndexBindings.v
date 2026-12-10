From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ActualFlatEdgeView NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes.
Module CSRReferenceSourceIndexBindings.
Strategy -100 [nut_pending nut_initial_known].
Definition positions : seq nat := [::23788;23792;23796;23800;23804;23808;23812].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_23788;lo_module_0_stmt_23792;lo_module_0_stmt_23796;lo_module_0_stmt_23800;lo_module_0_stmt_23804;lo_module_0_stmt_23808;lo_module_0_stmt_23812].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. intros Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source. apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + intros i Index. exact (OX_N.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (OX_N.all_list_member _ _ _ _ filter_certificate Member). Qed.
Print Assumptions pending.
End CSRReferenceSourceIndexBindings.
