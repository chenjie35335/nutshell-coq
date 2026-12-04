From Coq Require Import ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths.
From NutProof Require Import ScoreboardCoverageBase.

Module ScoreboardWriterExclusion.
Import ScoreboardCoverageBase.ScoreboardCoverageBase.

(* This is the logical consequence of coverage, not a reachability proof.
   Index zero is deliberately excluded: raw write intent may target x0. *)
Theorem free_nonzero_has_no_resident_writer (s : Store.t) index :
 pipeline_busy_coverage s ->
 0 < index -> index < 32 ->
 nth false (Store.acc (45968%num) s) index = false ->
 ~ (resident_writer s (7680%num) (7588%num) (7586%num) index \/
    resident_writer s (7568%num) (7476%num) (7474%num) index).
Proof.
 move=> Covered Positive Bound Free Writer.
 have Busy := Covered index Positive Bound Writer.
 rewrite Free in Busy. discriminate Busy.
Qed.

Theorem free_nonzero_excludes_both (s : Store.t) index :
 pipeline_busy_coverage s ->
 0 < index -> index < 32 ->
 nth false (Store.acc (45968%num) s) index = false ->
 (~ resident_writer s (7680%num) (7588%num) (7586%num) index) /\
 (~ resident_writer s (7568%num) (7476%num) (7474%num) index).
Proof.
 move=> Covered Positive Bound Free.
 have Excluded := free_nonzero_has_no_resident_writer s index Covered Positive Bound Free.
 split; move=> Writer.
 - exact (Excluded (or_introl Writer)).
 - exact (Excluded (or_intror Writer)).
Qed.

Print Assumptions free_nonzero_has_no_resident_writer.
Print Assumptions free_nonzero_excludes_both.
End ScoreboardWriterExclusion.
