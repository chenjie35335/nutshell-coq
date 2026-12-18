From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutUpdated Require Import CSRPortWritePolicy CSRPortTransaction CSRPortIssueEnable CSRPortOpcode
 CSRPortDecode CSRPortALU CSRPortData CSRPortIntent CSRPortSilent CSRPortRelaxed CSRPortRequestsPlain DUTAdd64Cone.
From NutUpdated Require Import CSRPortPlainMatch.
Module CSRPortPlainGroup.
Import CSRPortTransaction.CSRPortTransaction CSRPortPlainMatch.CSRPortPlainMatch.
Definition policyRelaxed x y f :=
 eligible x y f 76585%num 832 /\
 eligible x y f 76555%num 320 /\
 eligible x y f 76551%num 928 /\
 eligible x y f 76549%num 929.
Lemma issueRelaxed f x y : fetched f y -> matched f x y ->
 size (Store.acc 19671%num y) = 12 ->
 policyRelaxed x y f -> RequestsRelaxed.issue (Some x) y.
Proof.
 move=> F M L [A [B [C D]]]. unfold RequestsRelaxed.issue.
 split; first exact (grant f x y 10 832 76585%num ltac:(vm_compute; repeat split; reflexivity) F M L A).
 split; first exact (grant f x y 9 320 76555%num ltac:(vm_compute; repeat split; reflexivity) F M L B).
 split; first exact (grant f x y 10 928 76551%num ltac:(vm_compute; repeat split; reflexivity) F M L C).
 exact (grant f x y 10 929 76549%num ltac:(vm_compute; repeat split; reflexivity) F M L D).
Qed.
Print Assumptions issueRelaxed.
Definition policyAddr x y f :=
 eligible x y f 76537%num 947 /\
 eligible x y f 76539%num 946 /\
 eligible x y f 76541%num 945 /\
 eligible x y f 76543%num 944.
Lemma issueAddr f x y : fetched f y -> matched f x y ->
 size (Store.acc 19671%num y) = 12 ->
 policyAddr x y f -> RequestsAddr.issue (Some x) y.
Proof.
 move=> F M L [A [B [C D]]]. unfold RequestsAddr.issue.
 split; first exact (grant f x y 10 947 76537%num ltac:(vm_compute; repeat split; reflexivity) F M L A).
 split; first exact (grant f x y 10 946 76539%num ltac:(vm_compute; repeat split; reflexivity) F M L B).
 split; first exact (grant f x y 10 945 76541%num ltac:(vm_compute; repeat split; reflexivity) F M L C).
 exact (grant f x y 10 944 76543%num ltac:(vm_compute; repeat split; reflexivity) F M L D).
Qed.
Print Assumptions issueAddr.
Definition policyConfig x y f :=
 eligible x y f 76545%num 931 /\
 eligible x y f 76547%num 930 /\
 eligible x y f 76561%num 261 /\
 eligible x y f 76565%num 262.
Lemma issueConfig f x y : fetched f y -> matched f x y ->
 size (Store.acc 19671%num y) = 12 ->
 policyConfig x y f -> RequestsConfig.issue (Some x) y.
Proof.
 move=> F M L [A [B [C D]]]. unfold RequestsConfig.issue.
 split; first exact (grant f x y 10 931 76545%num ltac:(vm_compute; repeat split; reflexivity) F M L A).
 split; first exact (grant f x y 10 930 76547%num ltac:(vm_compute; repeat split; reflexivity) F M L B).
 split; first exact (grant f x y 9 261 76561%num ltac:(vm_compute; repeat split; reflexivity) F M L C).
 exact (grant f x y 9 262 76565%num ltac:(vm_compute; repeat split; reflexivity) F M L D).
Qed.
Print Assumptions issueConfig.
End CSRPortPlainGroup.
