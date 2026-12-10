From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require BranchInstruction ReferenceSLLWGuardExclusion.
Module ReferenceBranchSelection.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module G:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.
Definition row n:=nth B.row_32868 [::B.row_32868;B.row_32843;B.row_32818;B.row_32768;B.row_32793;B.row_32743]n.
Definition guard n:=B.guard_id(row n).
Lemma member n:n<6 ->List.In(row n)B.all_rows.
Proof. destruct n as[|[|[|[|[|[|n]]]]]];move=>Bound;try discriminate Bound.
 - unfold row;cbn[nth];unfold B.all_rows;do 96 right;left;reflexivity.
 - unfold row;cbn[nth];unfold B.all_rows;do 95 right;left;reflexivity.
 - unfold row;cbn[nth];unfold B.all_rows;do 94 right;left;reflexivity.
 - unfold row;cbn[nth];unfold B.all_rows;do 92 right;left;reflexivity.
 - unfold row;cbn[nth];unfold B.all_rows;do 93 right;left;reflexivity.
 - unfold row;cbn[nth];unfold B.all_rows;do 91 right;left;reflexivity.
Qed.
Lemma mask n:n<6 ->G.mask32(row n)=BranchInstruction.BranchInstruction.branch_mask.
Proof. destruct n as[|[|[|[|[|[|n]]]]]];move=>Bound;try discriminate Bound;reflexivity. Qed.
Lemma literal n:n<6 ->G.literal32(row n)=BranchInstruction.BranchInstruction.branch_literal n.
Proof. destruct n as[|[|[|[|[|[|n]]]]]];move=>Bound;try discriminate Bound;reflexivity. Qed.
Theorem selected_pattern {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)n:
 n<6 ->is_zero(Store.acc(guard n)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 BranchInstruction.BranchInstruction.ordinary_branch_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Bound Selected. exists n. split;first exact Bound.
 have Match:=G.selected_pattern(row n)view(member n Bound)Selected.
 by rewrite(mask n Bound)(literal n Bound)in Match.
Qed.
End ReferenceBranchSelection.
