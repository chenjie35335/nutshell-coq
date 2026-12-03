From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import FastLoEvaluation FastLoSegments PairedLoSegments.

Definition paired_test_code (identifier : VarOrder.T) : FC.stmt :=
 if identifier == (0%num) then @Sfcnct VarOrder.T (9%num) (@Eref VarOrder.T (3%num))
 else @Sinvalid VarOrder.T (5%num).
Definition paired_test_initial : indexed_segment :=
 IndexedSegment [::0%num;1%num] [::] VS.empty Store.empty
 (TE.add (5%num) (Fuint 1) (TE.empty _)) [::].
Definition paired_test_observe (result : option indexed_segment) :=
 match result with Some q => Some (idx_todo q,idx_known q,Store.acc (5%num) (idx_store q))
 | None => None end.

(* The first item is blocked. Executing the next ready item keeps that blocked
   item in its original place and writes the real symbolic-invalid result. *)
Example paired_first_ready_keeps_blocked_head :
 paired_test_observe
 (paired_advance FF.zero_choice_witness FF.Initial [::] [::] (TE.empty _) Store.empty
 (fun _ _ _ => None) paired_test_code 1 paired_test_initial) =
 Some ([::0%num],[::5%num],[::false]).
Proof. vm_compute. reflexivity. Qed.

(* The remaining dependency on 3 is not produced by that invalid assignment. *)
Example paired_still_blocked_is_failure :
 paired_advance FF.zero_choice_witness FF.Initial [::] [::] (TE.empty _) Store.empty
 (fun _ _ _ => None) paired_test_code 2 paired_test_initial = None.
Proof. vm_compute. reflexivity. Qed.

(* No new well-formed-choices assumption may be hidden in the optimized path. *)
Example paired_rejects_malformed_choice :
 paired_advance (fun _ _ _ _ => [::]) FF.Initial [::] [::] (TE.empty _) Store.empty
 (fun _ _ _ => None) paired_test_code 1 paired_test_initial = None.
Proof. vm_compute. reflexivity. Qed.

Example paired_scan_preserves_skipped_order :
 paired_choose (pair_segment_code paired_test_code [::0%num;0%num;1%num]) VS.empty =
 Some ((1%num,@Sinvalid VarOrder.T (5%num)),
 [::(0%num,paired_test_code (0%num));(0%num,paired_test_code (0%num))]).
Proof. vm_compute. reflexivity. Qed.
Print Assumptions paired_first_ready_keeps_blocked_head.
Print Assumptions paired_still_blocked_is_failure.
Print Assumptions paired_rejects_malformed_choice.
Print Assumptions paired_scan_preserves_skipped_order.
