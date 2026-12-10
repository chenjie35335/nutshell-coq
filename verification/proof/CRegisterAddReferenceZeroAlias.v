From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceX0ValueBindings.
Module CRegisterAddReferenceZeroAlias.
Theorem actual_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 9764%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 9763%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 exact(ReferenceX0ValueBindings.ReferenceX0ValueBindings.reference view 9764%num 9763%num 64 ltac:(cbn[ReferenceX0ValueBindings.ReferenceX0ValueBindings.statements List.In];tauto)ltac:(cbn[ReferenceX0ValueBindings.ReferenceX0ValueBindings.typed_fields List.In];tauto)).
Qed.
End CRegisterAddReferenceZeroAlias.
