From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
Module EXConsumeCaptureBindings.
Module C := LoCircuit.LoCircuit.
Lemma consume_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 55988 = lo_module_0_stmt_55988.
Proof. vm_compute. reflexivity. Qed.
Lemma consume_bound : 55988 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids.
Lemma consume_pending : List.In lo_module_0_stmt_55988 (C.pending lo_module_0_stmts).
Proof.
 unfold C.pending. apply List.filter_In. split.
 - rewrite -consume_nth. apply nth_list_member. exact consume_bound.
 - reflexivity.
Qed.
End EXConsumeCaptureBindings.
