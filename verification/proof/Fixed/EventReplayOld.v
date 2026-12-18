From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CSRZero CSRPortData CSRPortWindow CSRPortCursorBase CSRPortResetWarm
 RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow.
From NutFixed Require Import CSRPortPlainRead RFPortJointGuardVisible RFPortJointTrapVisible
 RFPortJointValueVisible RFPortJointSatpVisible RFPortJointIRQVisible EventReplayGuardISA
 EventReplayCauseISA EventReplaySavedPC EventReplayFaultISA EventReplayPlainISA EventReplaySatpISA
 EventReplayDelegISA EventReplayIRQISA.
Module EventReplayOld.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Section Read.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Variable initial:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Variables (xs:seq C.sample) (states:C.circuit_state) (x:Store.t) (past:seq Store.t) (rest:seq C.sample).
Hypothesis Log:RFObservation.logged choices initial xs states (x::past).
Hypothesis Cut:samples inputs=cat xs rest.
Theorem plain b:
 Store.acc (EventReplayPlainHistory.dut b) x=EventReplayPlainISA.processor b past /\
 Store.acc (EventReplayPlainHistory.physical b) x=EventReplayPlainISA.reference b true past.
Proof.
 have [p [prev [i [v [Old [X [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Whole:samples inputs=cat p (i::rest) by rewrite Cut Full cat_rcons.
 have [a [At [[D [_ R0]] _]]]:=EventReplayPlainHistory.history b _ _ _ _ _ _ Init Old.
 rewrite X (EventReplayPlainISA.left b _ _ _ _ _ Old) (EventReplayPlainISA.right _ _ _ Run _ Init b _ _ _ _ true Old Whole).
 destruct b.
 - have [A [_ B]]:=EventReplayPlainHistory.mscratch_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
 - have [A [_ B]]:=EventReplayPlainHistory.sscratch_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
 - have [A [_ B]]:=EventReplayPlainHistory.pmpcfg0_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
 - have [A [_ B]]:=EventReplayPlainHistory.pmpcfg1_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
 - have [A [_ B]]:=EventReplayPlainHistory.pmpaddr3_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
 - have [A [_ B]]:=EventReplayPlainHistory.pmpaddr2_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
 - have [A [_ B]]:=EventReplayPlainHistory.pmpaddr1_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
 - have [A [_ B]]:=EventReplayPlainHistory.pmpaddr0_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
 - have [A [_ B]]:=EventReplayPlainHistory.pmpcfg3_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
 - have [A [_ B]]:=EventReplayPlainHistory.pmpcfg2_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
 - have [A [_ B]]:=EventReplayPlainHistory.stvec_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
 - have [A [_ B]]:=EventReplayPlainHistory.scounteren_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
Qed.
Theorem deleg b:
 Store.acc (EventReplayDelegHistory.dut b) x=EventReplayDelegISA.processor b past /\
 Store.acc (EventReplayDelegHistory.physical b) x=EventReplayDelegISA.reference b true past.
Proof.
 have [p [prev [i [v [Old [X [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Whole:samples inputs=cat p (i::rest) by rewrite Cut Full cat_rcons.
 have [a [At [[D [_ R0]] _]]]:=EventReplayDelegHistory.history b _ _ _ _ _ _ Init Old.
 rewrite X (EventReplayDelegISA.left b _ _ _ _ _ Old) (EventReplayDelegISA.right _ _ _ Run _ Init b _ _ _ _ true Old Whole).
 destruct b.
 - have [A [_ B]]:=EventReplayDelegHistory.GuardEdges.mideleg_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
 - have [A [_ B]]:=EventReplayDelegHistory.GuardEdges.medeleg_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
 - have [A [_ B]]:=EventReplayDelegHistory.TrapEdges.mcounteren_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
Qed.
Theorem guard b:
 Store.acc (RFJointGuardLedger.dut b) x=EventReplayGuardISA.processor b past /\
 Store.acc (RFJointGuardLedger.physical b) x=EventReplayGuardISA.reference b true past.
Proof.
 have [p [prev [i [v [Old [X [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Whole:samples inputs=cat p (i::rest) by rewrite Cut Full cat_rcons.
 have [a [At [[D [_ R0]] _]]]:=RFJointGuardLedger.history b _ _ _ _ _ _ Init Old.
 rewrite X (EventReplayGuardISA.left b _ _ _ _ _ Old) (EventReplayGuardISA.right _ _ _ Run _ Init b _ _ _ _ true Old Whole).
 destruct b.
 - have [A [_ B]]:=RFJointGuardLedger.mtvec_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
 - have [A [_ B]]:=RFJointGuardLedger.mepc_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
Qed.
Theorem irq b:
 Store.acc (RFJointIRQLedger.dut b) x=EventReplayIRQISA.processor b past /\
 Store.acc (RFJointIRQLedger.physical b) x=EventReplayIRQISA.reference b true past.
Proof.
 have [p [prev [i [v [Old [X [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Whole:samples inputs=cat p (i::rest) by rewrite Cut Full cat_rcons.
 have [a [At [[D [_ R0]] _]]]:=RFJointIRQLedger.history b _ _ _ _ _ _ Init Old.
 rewrite X (EventReplayIRQISA.left b _ _ _ _ _ Old) (EventReplayIRQISA.right _ _ _ Run _ Init b _ _ _ _ true Old Whole).
 destruct b.
 - have [A [_ B]]:=RFJointIRQLedger.sip_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
 - have [A [_ B]]:=RFJointIRQLedger.sie_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
Qed.
Theorem fault b:
 Store.acc (RFJointValueLedger.dut b) x=EventReplayFaultISA.processor b past /\
 Store.acc (RFJointValueLedger.physical b) x=EventReplayFaultISA.reference b true past.
Proof.
 have [p [prev [i [v [Old [X [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Whole:samples inputs=cat p (i::rest) by rewrite Cut Full cat_rcons.
 have [a [At [[D [_ R0]] _]]]:=RFJointValueLedger.history b _ _ _ _ _ _ Init Old.
 rewrite X (EventReplayFaultISA.left b _ _ _ _ _ Old) (EventReplayFaultISA.right _ _ _ Run _ Init b _ _ _ _ true Old Whole).
 destruct b.
 - have [A [_ B]]:=RFJointValueLedger.mtval_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
 - have [A [_ B]]:=RFJointValueLedger.stval_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
Qed.
Theorem saved :
 Store.acc (RFJointTrapLedger.dut RFJointTrapLedger.SEPC) x=EventReplaySavedPC.processor  past /\
 Store.acc (RFJointTrapLedger.physical RFJointTrapLedger.SEPC) x=EventReplaySavedPC.reference  true past.
Proof.
 have [p [prev [i [v [Old [X [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Whole:samples inputs=cat p (i::rest) by rewrite Cut Full cat_rcons.
 have [a [At [[D [_ R0]] _]]]:=RFJointTrapLedger.history RFJointTrapLedger.SEPC _ _ _ _ _ _ Init Old.
 rewrite X (EventReplaySavedPC.left  _ _ _ _ _ Old) (EventReplaySavedPC.right _ _ _ Run _ Init  _ _ _ _ true Old Whole).
 - have [A [_ B]]:=RFJointTrapLedger.sepc_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
Qed.
Theorem cause b:
 Store.acc (RFJointTrapLedger.dut (RFJointTrapCause.slot b)) x=EventReplayCauseISA.processor b past /\
 Store.acc (RFJointTrapLedger.physical (RFJointTrapCause.slot b)) x=EventReplayCauseISA.reference b true past.
Proof.
 have [p [prev [i [v [Old [X [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Whole:samples inputs=cat p (i::rest) by rewrite Cut Full cat_rcons.
 have [a [At [[D [_ R0]] _]]]:=RFJointTrapLedger.history (RFJointTrapCause.slot b) _ _ _ _ _ _ Init Old.
 rewrite X (EventReplayCauseISA.left _ _ _ Init b _ _ _ Old) (EventReplayCauseISA.right _ _ _ Run _ Init b _ _ _ _ true Old Whole).
 destruct b.
 - have [A [_ B]]:=RFJointTrapLedger.scause_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
 - have [A [_ B]]:=RFJointTrapLedger.mcause_carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
Qed.
Theorem satp :
 Store.acc 76565%num x=EventReplaySatpISA.processor  past /\
 Store.acc 11069%num x=EventReplaySatpISA.reference  true past.
Proof.
 have [p [prev [i [v [Old [X [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Whole:samples inputs=cat p (i::rest) by rewrite Cut Full cat_rcons.
 have [a [At [[D [_ R0]] _]]]:=proj2 (proj2 (proj2 (RFJointSatpLedger.history  _ _ _ _ _ _ Init Old))).
 rewrite X (EventReplaySatpISA.left  _ _ _ _ _ Old) (EventReplaySatpISA.right _ _ _ Run _ Init  _ _ _ _ true Old Whole).
 - have [A [_ B]]:=RFJointSatpLedger.carry v EX _ At.
   exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
Qed.
End Read.
Definition audit:=(@plain,@deleg,@guard,@irq,@fault,@saved,@cause,@satp).
Print Assumptions audit.
End EventReplayOld.
