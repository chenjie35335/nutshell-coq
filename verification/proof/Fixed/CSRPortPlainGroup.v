From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import CSRPortWritePolicy CSRPortTransaction CSRPortIssueEnable CSRPortOpcode
 CSRPortDecode CSRPortALU CSRPortData CSRPortIntent CSRPortSilent CSRPortRelaxed CSRPortRequestsPlain DUTAdd64Cone.
From NutFixed Require Import CSRPortPlainMatch CSRPortPlainOther CSRPortPlainOmit CSRPortConfig CSRPortAddr.
Module CSRPortPlainGroup.
Import CSRPortTransaction.CSRPortTransaction CSRPortPlainMatch.CSRPortPlainMatch.
(* Factor the shared decode tree before instantiating concrete addresses.
   This keeps conversion on the repeated branch tails independent of n. *)
Import CSRPortWritePolicy.CSRPortWritePolicy CSRPortPlainOther.CSRPortPlainOther
 CSRPortRelaxed.CSRPortRelaxed.
Lemma shared_grant b f x y w n v :
 b = CSRPortIntent.CSRPortIntent.branch -> code w n -> fetched f y -> matched f x y ->
 size (Store.acc 19671%num y) = 12 -> eligible x y f v n ->
 corresponds (Some x) v (fun s=>port s w n) (CSRPortPlainOmit.CSRPortPlainOmit.template b y n).
Proof.
 move=> -> Code Fetch Match Len Allow.
 have Grant:=grant f x y w n v Code Fetch Match Len Allow.
 rewrite (shared y n) in Grant. exact Grant.
Qed.
Definition policyRelaxed x y f :=
 eligible x y f 76597%num 832 /\
 eligible x y f 76567%num 320 /\
 eligible x y f 76563%num 928 /\
 eligible x y f 76561%num 929.
Lemma issueRelaxed f x y : fetched f y -> matched f x y ->
 size (Store.acc 19671%num y) = 12 ->
 policyRelaxed x y f -> RequestsRelaxed.issue (Some x) y.
Proof.
 move=> F M L [A [B [C D]]]. unfold RequestsRelaxed.issue.
 split; first exact (shared_grant CSRPortIntent.CSRPortIntent.branch f x y 10 832 76597%num Logic.eq_refl ltac:(vm_compute; repeat split; reflexivity) F M L A).
 split; first exact (shared_grant CSRPortIntent.CSRPortIntent.branch f x y 9 320 76567%num Logic.eq_refl ltac:(vm_compute; repeat split; reflexivity) F M L B).
 split; first exact (shared_grant CSRPortIntent.CSRPortIntent.branch f x y 10 928 76563%num Logic.eq_refl ltac:(vm_compute; repeat split; reflexivity) F M L C).
 exact (shared_grant CSRPortIntent.CSRPortIntent.branch f x y 10 929 76561%num Logic.eq_refl ltac:(vm_compute; repeat split; reflexivity) F M L D).
Qed.
Print Assumptions issueRelaxed.
Definition policyAddr x y f :=
 eligible x y f 76549%num 947 /\
 eligible x y f 76551%num 946 /\
 eligible x y f 76553%num 945 /\
 eligible x y f 76555%num 944.
Lemma issueAddr f x y : fetched f y -> matched f x y ->
 size (Store.acc 19671%num y) = 12 ->
 policyAddr x y f -> RequestsAddr.issue (Some x) y.
Proof.
 move=> F M L [A [B [C D]]]. unfold RequestsAddr.issue.
 split; first exact (shared_grant CSRPortAddrIntent.branch f x y 10 947 76549%num Logic.eq_refl ltac:(vm_compute; repeat split; reflexivity) F M L A).
 split; first exact (shared_grant CSRPortAddrIntent.branch f x y 10 946 76551%num Logic.eq_refl ltac:(vm_compute; repeat split; reflexivity) F M L B).
 split; first exact (shared_grant CSRPortAddrIntent.branch f x y 10 945 76553%num Logic.eq_refl ltac:(vm_compute; repeat split; reflexivity) F M L C).
 exact (shared_grant CSRPortAddrIntent.branch f x y 10 944 76555%num Logic.eq_refl ltac:(vm_compute; repeat split; reflexivity) F M L D).
Qed.
Print Assumptions issueAddr.
Definition policyConfig x y f :=
 eligible x y f 76557%num 931 /\
 eligible x y f 76559%num 930 /\
 eligible x y f 76573%num 261 /\
 eligible x y f 76577%num 262.
Lemma issueConfig f x y : fetched f y -> matched f x y ->
 size (Store.acc 19671%num y) = 12 ->
 policyConfig x y f -> RequestsConfig.issue (Some x) y.
Proof.
 move=> F M L [A [B [C D]]]. unfold RequestsConfig.issue.
 split; first exact (shared_grant CSRPortConfigIntent.branch f x y 10 931 76557%num Logic.eq_refl ltac:(vm_compute; repeat split; reflexivity) F M L A).
 split; first exact (shared_grant CSRPortConfigIntent.branch f x y 10 930 76559%num Logic.eq_refl ltac:(vm_compute; repeat split; reflexivity) F M L B).
 split; first exact (shared_grant CSRPortConfigIntent.branch f x y 9 261 76573%num Logic.eq_refl ltac:(vm_compute; repeat split; reflexivity) F M L C).
 exact (shared_grant CSRPortConfigIntent.branch f x y 9 262 76577%num Logic.eq_refl ltac:(vm_compute; repeat split; reflexivity) F M L D).
Qed.
Print Assumptions issueConfig.
End CSRPortPlainGroup.
