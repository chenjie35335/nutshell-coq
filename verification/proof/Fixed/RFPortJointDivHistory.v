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
 PCPortRegisters CSRPortCursorBase EventPortCommitRegisters.
From NutFixed Require Import EventPortCommit.
From NutFixed Require Import ForwardNodes CSRPortEntryRegister RFPortJointEntry.
From NutFixed Require Import RFPortJointNoAGates RFPortJointClockPins RFPortJointEntryHistory.
From NutFixed Require Import RFPortJointMulSignals RFPortJointDivSignals RFPortJointMulOutput
 RFPortJointReadReset RFPortJointMulStages RFPortJointDivReset.
From NutFixed Require Import RFPortJointDivLedger RFPortJointDivAdvance.
From NutFixed Require Import RFPortObservation RFPortJointDivPhase RFPortJointMulValid.
From NutProof Require Import LoRunPrefixSamples.
Module RFJointDivHistory.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFObservation RFJointDivPhase
 LoRunPrefixSamples.LoRunPrefixSamples RFJointMulSignals.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Lemma execution choices initial xs states stores :
 logged choices initial xs states stores -> ProtocolRun.execute choices initial xs states.
Proof.
 move=> Log. induction Log as [|p prev tail sample states st Log IH Eval Root];first reflexivity.
 unfold ProtocolRun.execute in IH |- *.
 rewrite -cats1 R.execute_samples_append add0n IH. exact (f_equal (fun outcome:option C.circuit_state => match outcome with Some s => Some s | None => None end) Eval).
Qed.
Theorem prefix choices inputs result start xs prev past:
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start ->
 logged choices start xs prev past ->
 forall rest, samples inputs=xs++rest ->
 forall p i states (v:edge_view choices p prev i states), legal (lane_store v) past.
Proof.
 move=> Run Init Log. induction Log as [|q older prior j prev st Tail IH Eval Root].
 - move=> rest Split p i states v. exact (cold _ _ (RFJointDivAdvance.initial v Init)).
 - move=> rest Split p i states v.
   have Full:samples inputs=q++j::rest by rewrite Split -cats1 -catA.
   have [w _]:=successful_edge_view _ _ _ _ _ Eval.
   have Same:view_state w=st.
   { have E:=Logic.eq_trans (Logic.eq_sym (view_root w)) Root. by injection E. }
   subst st. exact (advance w v prior (IH _ Full _ _ _ w)
     (RFJointDivReset.normal _ _ _ _ _ _ _ _ _ w Run Init Full (execution _ _ _ _ _ Tail) Eval)).
Qed.
Theorem window choices inputs result start xs prev past rest p i states
 (v:edge_view choices p prev i states):
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start ->
 logged choices start xs prev past -> samples inputs=xs++rest ->
 Store.acc 8367%num (lane_store v)=from_nat 3 2 ->
 Store.acc 75994%num (lane_store v)=[::true] ->
 division (lane_store v)=true ->
 is_zero (Store.acc 8856%num (lane_store v))=false ->
 RFJointDivLedger.track 4 (lane_store v) past.
Proof.
 move=> Run Init Log Seq Unit Live Div Fire.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have Valid:=RFJointMulValid.actual Snap (RFJointNoAGates.w8409 Snap) (RFJointNoAGates.w8351 Snap).
 have Want:RFJointDivSignals.wants_div (lane_store v)=true.
 { unfold lane_store in Live. rewrite (path_value Snap _ _ _ _ EventPortCommit.EventPortCommit.accepted) Valid once in Live.
   injection Live as A. rewrite /RFJointDivSignals.wants_div Div /valid Unit eqxx. unfold lane_store. by rewrite A. }
 exact (RFJointDivPhase.result Snap past (prefix _ _ _ _ _ _ _ Run Init Log _ Seq _ _ _ v) Want Fire).
Qed.
Print Assumptions window.
End RFJointDivHistory.
