From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseMixedTraceV6 RFPhaseSLLINormalLocalStep RFPhaseSRLINormalLocalStep RFPhaseSRAINormalLocalStep.
Module RFPhaseMixedTraceV7.

Definition immediate_shift_case(before after:Store.t):Prop:=
 (is_zero(Store.acc 30114%num after)=false \/is_zero(Store.acc 30039%num after)=false \/is_zero(Store.acc 29962%num after)=false) /\
 Store.acc 7879%num before=from_nat 3 0.
Definition allowed k before after:Prop:=NutProof.RFPhaseMixedTraceV6.RFPhaseMixedTraceV6.allowed k before after \/immediate_shift_case before after.
Theorem previous_policy_included k before after:NutProof.RFPhaseMixedTraceV6.RFPhaseMixedTraceV6.allowed k before after ->allowed k before after.
Proof. move=>Old. left. exact Old. Qed.
Theorem active_handler choices:RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices allowed.
Proof.
 move=>k older i0 s0 i1 s1 tokens stores events before after owner Ledger Evaluate Slot Reset Policy Previous.
 destruct Policy as[Old|[Active FU]].
 - exact(NutProof.RFPhaseMixedTraceV6.RFPhaseMixedTraceV6.active_handler choices k older i0 s0 i1 s1 tokens stores events before after owner Ledger Evaluate Slot Reset Old Previous).
 - destruct Active as[Left|[Right|Signed]].
   + exact(RFPhaseSLLINormalLocalStep.RFPhaseSLLINormalLocalStep.normal_step choices k older i0 s0 i1 s1 tokens stores events Ledger before after Evaluate Left Reset FU Previous).
   + exact(RFPhaseSRLINormalLocalStep.RFPhaseSRLINormalLocalStep.normal_step choices k older i0 s0 i1 s1 tokens stores events Ledger before after Evaluate Right Reset FU Previous).
   + exact(RFPhaseSRAINormalLocalStep.RFPhaseSRAINormalLocalStep.normal_step choices k older i0 s0 i1 s1 tokens stores events Ledger before after Evaluate Signed Reset FU Previous).
Qed.
Print Assumptions active_handler.
End RFPhaseMixedTraceV7.
