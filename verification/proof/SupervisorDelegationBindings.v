From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTFrontendOpcodeBindings ActualFlatEdgeView ActualRegisterLane.
Module SupervisorDelegationBindings.

Definition positions:seq nat:=[::20195;20196;20197;20198;20200;19379;19607;20747;20748;20835;20836].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_20195;lo_module_0_stmt_20196;lo_module_0_stmt_20197;lo_module_0_stmt_20198;lo_module_0_stmt_20200;lo_module_0_stmt_19379;lo_module_0_stmt_19607;lo_module_0_stmt_20747;lo_module_0_stmt_20748;lo_module_0_stmt_20835;lo_module_0_stmt_20836].
Lemma slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filters:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids.
Lemma pending st:List.In st statements ->List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold firrtl.LoCircuit.LoCircuit.pending;apply List.filter_In;split.
 - rewrite -slice in Member.
   apply(DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts positions).
   + move=>n In. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds In).
   + exact Member.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filters Member).
Qed.
End SupervisorDelegationBindings.
