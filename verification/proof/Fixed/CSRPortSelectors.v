From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import CheckerRows.
Import CheckerRows.CheckerRows.
From NutFixed Require Import CSRPortPlainRead.
Module CSRPortSelectors.
Import CSRPortPlainRead.CSRPortPlainRead.
Definition aligned x y :=
 Store.acc 78898%num x = Store.acc 19671%num y /\
 size (Store.acc 19671%num y) = 12 /\
 size (Store.acc 79019%num x) = 1.
Definition selected y := exists r, Store.acc 19671%num y = from_nat 12 (number r).
End CSRPortSelectors.
