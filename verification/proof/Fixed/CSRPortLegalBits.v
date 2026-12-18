From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import CheckerRows CheckerSnapshot CSRPortOpcode CSRPortDecode CSRPortData
 CSRPortWritePolicy FixedCSRCommon FixedCSRGuards FixedCSRPermit FixedCSRImplemented FixedCSRAllowed.
Module CSRPortLegalBits.
Import CSRPortOpcode.CSRPortOpcode.
Definition requests_write f s := match f with RW | RWI=>true | _=>Store.acc 26367%num s != zeros 5 end.
Definition mapped f := match f with
 | RW=>FixedCSRCommon.FixedCSRCommon.RW | RS=>FixedCSRCommon.FixedCSRCommon.RS
 | RC=>FixedCSRCommon.FixedCSRCommon.RC | RWI=>FixedCSRCommon.FixedCSRCommon.RWI
 | RSI=>FixedCSRCommon.FixedCSRCommon.RSI | RCI=>FixedCSRCommon.FixedCSRCommon.RCI end.
Definition denied (s:Store.t) := @FixedCSRPermit.FixedCSRPermit.insufficient s.
Definition privilege_prior (x y:Store.t) := Store.acc 76658%num x = Store.acc 19164%num y.
End CSRPortLegalBits.
