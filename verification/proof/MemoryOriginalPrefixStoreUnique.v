From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require DUTMemoryReportWidthOwnerExecution.
Module MemoryOriginalPrefixStoreUnique.

Lemma equal_sized_prefix (A:Type)(left right suffix_left suffix_right:seq A):
 size left=size right ->left++suffix_left=right++suffix_right ->left=right.
Proof.
 revert right. induction left as[|a left IH];move=>right;destruct right as[|b right];move=>Length Whole;try discriminate Length;first reflexivity.
 have Rest:size left=size right:=@Nat.succ_inj (size left) (size right) Length.
 injection Whole as Head Tail. subst b. f_equal. exact(IH right Rest Tail).
Qed.
(* The complete original input prefix, not equality of final states, fixes
   each reached store. Both runs use the same choices and initial state. *)
Theorem reached_store choices initial whole id left right:
 NutProof.DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole id left ->NutProof.DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole id right ->left=right.
Proof.
 move=>[pl[fl[sl[vl[WholeL[LengthL[RunL[RootL StoreL]]]]]]]]
 [pr[fr[sr[vr[WholeR[LengthR[RunR[RootR StoreR]]]]]]]].
 have Length:size pl=size pr by rewrite LengthL LengthR.
 have Prefix:pl=pr.
 { apply(equal_sized_prefix _ pl pr fl fr Length). by rewrite -WholeL -WholeR. }
 rewrite Prefix in RunL. rewrite RunL in RunR. injection RunR as States. subst sr.
 rewrite RootL in RootR. injection RootR as State. subst vr.
 by rewrite StoreL StoreR.
Qed.
End MemoryOriginalPrefixStoreUnique.
