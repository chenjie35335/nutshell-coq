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
From NutFixed Require Import RFPortJointStatusCarry RFPortJointMisaVisible CSRPortMisaStep CSRPortIRQPorts.
Module EventReplayPrivRead.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Definition machine (past:seq Store.t):=if past is _::_ then RFJointMisaLedger.replay past else zeros 64.
Definition reference (past:seq Store.t):=if past is _::_ then CSRPortIRQPorts.CSRPortIRQPorts.misa_reset else zeros 64.
Section Read.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Variable initial:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Variables (xs:seq C.sample) (states:C.circuit_state) (x:Store.t) (past:seq Store.t) (rest:seq C.sample).
Hypothesis Log:RFObservation.logged choices initial xs states (x::past).
Hypothesis Cut:samples inputs=cat xs rest.
Theorem status:
 Store.acc 76599%num x=RFJointStatusCarry.core past /\
 Store.acc 11523%num x=RFJointStatusCarry.spec past.
Proof.
 have [p [prev [i [v [Old [X [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [a [At [[D [_ R0]] _]]]:=RFJointStatusCarry.history _ _ _ _ _ _ Init Old.
 have [A [_ B]]:=RFJointStatusCarry.carry v EX _ At.
 rewrite X. exact (conj (Logic.eq_trans A D) (Logic.eq_trans B R0)).
Qed.
Lemma initial_shape p prev older:RFObservation.logged choices initial p prev older ->
 (if p is _::_ then true else false)=(if older is _::_ then true else false).
Proof. move=> L. destruct L as [|q prev0 older0 sample state st Earlier Eval Root];first reflexivity. by destruct q. Qed.
Theorem misa:
 Store.acc 76609%num x=machine past /\ Store.acc 11521%num x=reference past.
Proof.
 have [p [prev [i [v [Old [X [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Whole:samples inputs=cat p (i::rest) by rewrite Cut Full cat_rcons.
 have Start:=RFJointMode.startup _ _ _ Run. rewrite Whole in Start.
 have High:RFJointMode.high p by destruct p;[exact Logic.I|exact Start].
 have [a [At D]]:=RFJointMisaLedger.history _ _ _ _ _ _ Init Old High.
 have Known:=proj2 (RFJointMode.history _ _ _ _ _ _ Init Old High).
 have Shape:=initial_shape _ _ _ Old.
 have DUT:Store.acc 76609%num (C.next_registers a)=machine past.
 { destruct p,past;try discriminate Shape;exact D. }
 have Ref:CSRPortMisaStep.CSRPortMisaStep.saved (reference past) prev.
 { destruct p as [|head tail].
   - have [Same Empty]:=Known. rewrite Same Empty. exact (CSRPortMisaStep.CSRPortMisaStep.initial _ _ _ Init).
   destruct past;first discriminate Shape. exact Known. }
 have [r [Here R0]]:=Ref.
 rewrite X. exact (conj (Logic.eq_trans (proj1 (RFJointMisaLedger.carry v EX _ At)) DUT)
  (Logic.eq_trans (proj2 (proj2 (RFJointMisaLedger.carry v EX _ Here))) R0)).
Qed.
End Read.
Definition audit:=(@status,@misa).
Print Assumptions audit.
End EventReplayPrivRead.
