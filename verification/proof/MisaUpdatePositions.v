From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var.
From firrtl Require Import Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel MisaUpdateExpressions MisaWriteMask.
Module MisaUpdatePositions.
Module U := MisaUpdateExpressions.MisaUpdateExpressions.
Module W := MisaWriteMask.MisaWriteMask.
Definition positions := [::19074;19479;21456;51689;54562].
Definition statements : seq (fstmt VarOrder.T) := [::
 @Snode VarOrder.T (43907%num) W.mask_body;
 @Snode VarOrder.T (41985%num) U.write_select;
 @Sfcnct VarOrder.T (41911%num) U.reset_select;
 @Snode VarOrder.T (14580%num) U.reference_valid_select;
 @Sfcnct VarOrder.T (9697%num) U.reference_reset_select].
Lemma actual_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_bounded : all (fun i => i < size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions actual_slice.
End MisaUpdatePositions.
