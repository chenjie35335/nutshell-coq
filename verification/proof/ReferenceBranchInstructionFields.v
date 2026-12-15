From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require BranchInstruction ReferenceBranchSelection ReferenceMemoryInstructionView.
Module ReferenceBranchInstructionFields.




Lemma zero_not_branch:~NutProof.BranchInstruction.BranchInstruction.ordinary_branch_pattern(from_nat 32 0).
Proof.
 move=>[n[Bound Match]].
 destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;vm_compute in Match;discriminate Match.
Qed.
Lemma nop_not_branch:~NutProof.BranchInstruction.BranchInstruction.ordinary_branch_pattern(from_nat 32 19).
Proof.
 move=>[n[Bound Match]].
 destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;vm_compute in Match;discriminate Match.
Qed.
Theorem active_instruction {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)n:
 n<6 ->is_zero(Store.acc(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.guard n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 is_zero(Store.acc 41233%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 32(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Bound Active.
 have Pattern:=NutProof.ReferenceBranchSelection.ReferenceBranchSelection.selected_pattern view n Bound Active.
 have Shape:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view.
 case Valid:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Shape.
 - rewrite Shape in Pattern. exact(False_ind _ (zero_not_branch Pattern)).
 - case Original:(is_zero(Store.acc 41233%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Shape.
   + rewrite Shape in Pattern. exact(False_ind _ (nop_not_branch Pattern)).
   + exact(conj Valid(conj Original Shape)).
Qed.
End ReferenceBranchInstructionFields.
