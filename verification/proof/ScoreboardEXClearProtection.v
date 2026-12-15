From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane
 ScoreboardClearMask ScoreboardIndexBits.
Module ScoreboardEXClearProtection.


Theorem live_ex_destination_not_cleared {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) index :
 Store.acc (8009%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true] ->
 Store.acc (7963%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true] ->
 Store.acc (7962%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = from_nat 5 index ->
 0 < index -> index < 32 ->
 nth false (Store.acc (46032%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) index = false.
Proof.
 move=> Live Raw Dest Positive Bound.
 case Same: (Store.acc (8027%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) == from_nat 5 index).
 - have Equal := eqP Same.
   have Matching : Store.acc (8027%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
     Store.acc (7962%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) by rewrite Equal Dest.
   have Nonzero : Store.acc (8027%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) <> nseq 5 false.
   { rewrite Equal. exact (ScoreboardIndexBits.ScoreboardIndexBits.nonzero_encoding index Positive Bound). }
   rewrite (ScoreboardClearMask.ScoreboardClearMask.live_ex_same_destination_protects_clear
     view Live Raw Matching Nonzero).
   by rewrite nth_nseq Bound.
 - have Alternatives := ScoreboardClearMask.ScoreboardClearMask.clear_only_wb_destination view.
   destruct Alternatives as [Zero|Onehot].
   + by rewrite Zero nth_nseq Bound.
   + rewrite Onehot (ScoreboardIndexBits.ScoreboardIndexBits.onehot_at_encoded _ index
       (ScoreboardClearMask.ScoreboardClearMask.wb_rd_width view) Bound).
     exact Same.
Qed.
Print Assumptions live_ex_destination_not_cleared.
End ScoreboardEXClearProtection.
