From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 LSUResponseRegister RFPortJointPageAlready RFPortJointPageToken
 RFPortJointTokenLaw RFPortJointTokenStep.
Module RFJointTokenHistory.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFJointTokenStep.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Theorem current choices phase previous sample states
 (view:edge_view choices phase previous sample states) old :
 C.state_at [::] previous=Some old -> coherent (C.next_registers old) -> coherent (lane_store view).
Proof.
 move=> Root. unfold coherent.
 by rewrite (LSUResponseRegister.LSUResponseRegister.current_carry view old Root)
            (RFJointPageToken.current_carry view old Root)
            (RFJointPageAlready.current_carry view old Root).
Qed.
Section Prefix.
Variables (choices:F.invalid_choices) (init:C.sample) (start:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start.
Theorem history xs prev :
 ProtocolRun.execute choices start xs prev ->
 exists old,C.state_at [::] prev=Some old /\ coherent (C.next_registers old).
Proof.
 elim/last_ind:xs prev=>[|xs i IH] prev Trace.
 - change (Some start=Some prev) in Trace. injection Trace as Eq. subst prev.
   have [one [R1 [_ T]]]:=RFJointPageToken.initialized choices init start Init.
   have [two [R2 [_ M]]]:=RFJointPageAlready.initialized choices init start Init.
   rewrite R1 in R2. injection R2 as Same. subst two.
   exists one. split;first exact R1. exists false,false. split;first exact T. split;first exact M.
   by unfold RFJointTokenLaw.linked;discriminate.
 - have [before [Earlier Eval]]:=ProtocolRun.split_last choices start xs i prev Trace.
   have [v _]:=successful_edge_view _ _ _ _ _ Eval.
   have [old [Root Prev]]:=IH _ Earlier.
   exists (view_state v). split;first exact (view_root v).
   exact (advance choices init start xs _ _ _ _ v Init Earlier
       (current choices _ _ _ _ v old Root Prev)).
Qed.
Theorem translating xs phase previous sample states (v:edge_view choices phase previous sample states):
 ProtocolRun.execute choices start xs previous ->
 Store.acc 3566%num (lane_store v)=[::true] ->
 Store.acc 3542%num (lane_store v)=[::false] ->
 Store.acc 80458%num (lane_store v)=[::true;false].
Proof.
 move=> Exec T M. have [old [Root Prev]]:=history xs previous Exec.
 have [a [b [A [B L]]]]:=current choices _ _ _ _ v old Root Prev.
 rewrite A in T. rewrite B in M. injection T as X. injection M as Y.
 exact (L X Y).
Qed.
End Prefix.
Print Assumptions history.
Print Assumptions translating.
End RFJointTokenHistory.
