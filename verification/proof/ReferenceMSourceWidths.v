From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths.
From NutProof Require ReferenceRFIndexedRead ParameterizedRFTransitionCone.
Module ReferenceMSourceWidths.




Definition port0:=nth(NutProof.ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ReadPort VarOrder.default[::]VarOrder.default)NutProof.ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports 0.
Definition port1:=nth(NutProof.ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ReadPort VarOrder.default[::]VarOrder.default)NutProof.ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports 1.
Lemma member0:List.In port0 NutProof.ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports.
Proof. unfold port0. cbn[nth NutProof.ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports]. by left. Qed.
Lemma member1:List.In port1 NutProof.ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports.
Proof. unfold port1. cbn[nth NutProof.ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports]. right. by left. Qed.
Lemma root0:NutProof.ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.read_root port0=20102%num.
Proof. vm_compute. reflexivity. Qed.
Lemma root1:NutProof.ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.read_root port1=22466%num.
Proof. vm_compute. reflexivity. Qed.
Theorem actual_widths {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 size(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64 /\size(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64.
Proof.
 have Left:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read port0 view member0.
 have Right:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read port1 view member1.
 rewrite root0 in Left. rewrite root1 in Right.
 split;[by rewrite Left NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low|by rewrite Right NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low].
Qed.
Print Assumptions actual_widths.
End ReferenceMSourceWidths.
