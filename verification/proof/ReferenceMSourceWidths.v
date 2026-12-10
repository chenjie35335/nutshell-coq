From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths.
From NutProof Require ReferenceRFIndexedRead ParameterizedRFTransitionCone.
Module ReferenceMSourceWidths.
Module B:=ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition port0:=nth(B.ReadPort VarOrder.default[::]VarOrder.default)B.ports 0.
Definition port1:=nth(B.ReadPort VarOrder.default[::]VarOrder.default)B.ports 1.
Lemma member0:List.In port0 B.ports.
Proof. unfold port0. cbn[nth B.ports]. by left. Qed.
Lemma member1:List.In port1 B.ports.
Proof. unfold port1. cbn[nth B.ports]. right. by left. Qed.
Lemma root0:B.read_root port0=20102%num.
Proof. vm_compute. reflexivity. Qed.
Lemma root1:B.read_root port1=22466%num.
Proof. vm_compute. reflexivity. Qed.
Theorem actual_widths {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 size(Store.acc 20102%num(L.lane_store view))= 64 /\size(Store.acc 22466%num(L.lane_store view))= 64.
Proof.
 have Left:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read port0 view member0.
 have Right:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read port1 view member1.
 rewrite root0 in Left. rewrite root1 in Right.
 split;[by rewrite Left P.fit_uint_low size_low|by rewrite Right P.fit_uint_low size_low].
Qed.
Print Assumptions actual_widths.
End ReferenceMSourceWidths.
