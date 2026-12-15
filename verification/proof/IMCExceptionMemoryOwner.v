From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require FrontendIMCLegalInstructionDomain IMStartupResetExecutionDomain.
From NutProof Require IMCExceptionEventHistory IMCExceptionMemoryBranch.
Module IMCExceptionMemoryOwner.
(* During induction the event history ends one cycle before the checker.
   The current slot may be a trap and is classified separately. *)
Definition context_at choices initial whole k (s:Store.t) :=
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole /\
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole /\
 IMCExceptionEventHistory.IMCExceptionEventHistory.prefix choices initial whole (Nat.pred k) /\
 IMCExceptionMemoryBranch.IMCExceptionMemoryBranch.classified s.
End IMCExceptionMemoryOwner.
