From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var.
From NutProof Require Import FastKeyCertificates.
From NutProof.checkpoints Require Import NutCoreSegment002Known.
Time Eval vm_compute in N.of_nat(size checkpoint_known_002).
Time Definition checkpoint_raw_cache_probe := Eval vm_compute in VS.MSet.this(key_set checkpoint_known_002).
