From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFCompressedEvenFinishControl IBFCompressedFinishPartitionControl.
Module IBFCompressedFinishControlPartition.





Theorem actual_finish {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)extra upper middle:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3(if middle then (if upper then 6 else 2) else (if upper then 4 else 0)) ->
 Store.acc 51324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=true ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 (middle||nth false(Store.acc 46500%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))0)=true ->
 Store.acc 51294%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 0 /\
 Store.acc 51410%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>State Offset Compressed Fire Mask Finish. destruct middle.
 - split;first exact(NutProof.IBFCompressedEvenFinishControl.IBFCompressedEvenFinishControl.actual_next_idle view extra upper State Offset Compressed Fire Mask).
   have[b0[b1[b2[b3[iv Front]]]]]:=NutProof.IBFCompressedEvenFinishControl.IBFCompressedEvenFinishControl.actual_frontier view extra upper State Offset Compressed Fire Mask.
   exact(proj2(NutProof.IBFCompressedEvenFinishControl.IBFCompressedEvenFinishControl.actual_fact view NutProof.IBFCompressedEvenFinishControl.IBFCompressedEvenFinishControl.CanSequential extra upper b0 b1 b2 b3 iv Front)).
 - change(nth false(Store.acc 46500%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))0=true)in Finish.
   split;first exact(NutProof.IBFCompressedFinishPartitionControl.IBFCompressedFinishPartitionControl.actual_branch_finish view extra upper State Offset Compressed Fire Mask Finish).
   have[b0[b1[b2[b3[iv Front]]]]]:=NutProof.IBFCompressedFinishPartitionControl.IBFCompressedFinishPartitionControl.actual_frontier view extra upper State Offset Compressed Fire Mask.
   have[_ Branch]:=(proj1(List.Forall_forall _ _)Front)(46500%num,(Fuint 4,[::b0;b1;b2;b3]))ltac:(cbn[NutProof.IBFCompressedFinishPartitionControl.IBFCompressedFinishPartitionControl.frontier List.In];tauto).
   rewrite Branch /= in Finish. subst b0.
   exact(proj2(NutProof.IBFCompressedFinishPartitionControl.IBFCompressedFinishPartitionControl.actual_fact view NutProof.IBFCompressedFinishPartitionControl.IBFCompressedFinishPartitionControl.CanSequential extra upper true b1 b2 b3 iv Front)).
Qed.
End IBFCompressedFinishControlPartition.
Print Assumptions IBFCompressedFinishControlPartition.actual_finish.
