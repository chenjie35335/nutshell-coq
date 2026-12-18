From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot CheckerRows CheckerWiring.
Module XbarCacheReset.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Lemma xbar_path : chain S.table S.base regs 1 271%num 2%num [::102739].
Proof. vm_compute; reflexivity. Qed.
Lemma cache_path : chain S.table S.base regs 1 59%num 2%num [::102850].
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem equal {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 Store.acc 271%num (lane_store view) = Store.acc 59%num (lane_store view).
Proof.
 have Snap := ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have X := path_value Snap 1 271%num 2%num [::102739] xbar_path.
 have K := path_value Snap 1 59%num 2%num [::102850] cache_path.
 exact (Logic.eq_trans X (Logic.eq_sym K)).
Qed.
Print Assumptions equal.
End XbarCacheReset.
