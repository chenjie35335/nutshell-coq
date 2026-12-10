From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceBitwiseImmediateI ReferenceBitwiseImmediatePaths.
Module ReferenceCLIResultAlias.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Theorem actual_result {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc 26675%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 23896%num(L.lane_store view)).
Proof.
 exact(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(308,87)26675%num 23896%num 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 23896%num Logic.eq_refl)).
Qed.
End ReferenceCLIResultAlias.
