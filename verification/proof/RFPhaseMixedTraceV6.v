From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseMixedTraceV5 RFPhaseSRLNormalLocalStep RFPhaseSRANormalLocalStep.
Module RFPhaseMixedTraceV6.
Module M:=RFPhaseMixedTraceV5.RFPhaseMixedTraceV5.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Definition srl_case(before after:Store.t):Prop:=
 is_zero(Store.acc 29563%num after)=false /\
 Store.acc 7879%num before=from_nat 3 0.
Definition sra_case(before after:Store.t):Prop:=
 is_zero(Store.acc 29483%num after)=false /\
 Store.acc 7879%num before=from_nat 3 0.
Definition allowed k before after:Prop:=M.allowed k before after \/srl_case before after \/sra_case before after.
Theorem previous_policy_included k before after:M.allowed k before after ->allowed k before after.
Proof. move=>Old. left. exact Old. Qed.
Theorem active_handler choices:RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices allowed.
Proof.
 move=>k older i0 s0 i1 s1 tokens stores events before after owner Ledger Evaluate Slot Reset Policy Previous.
 destruct Policy as[Old|[[Active FU]|[Active FU]]].
 - exact(M.active_handler choices k older i0 s0 i1 s1 tokens stores events before after owner Ledger Evaluate Slot Reset Old Previous).
 - exact(RFPhaseSRLNormalLocalStep.RFPhaseSRLNormalLocalStep.normal_step choices k older i0 s0 i1 s1 tokens stores events Ledger before after Evaluate Active Reset FU Previous).
 - exact(RFPhaseSRANormalLocalStep.RFPhaseSRANormalLocalStep.normal_step choices k older i0 s0 i1 s1 tokens stores events Ledger before after Evaluate Active Reset FU Previous).
Qed.
Print Assumptions active_handler.
End RFPhaseMixedTraceV6.
