From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutProof Require Import DecoderMaskProjection LoExpressionFacts.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerWiring
 CheckerSnapshot RFPortRun RFPortObservation RFPortJointWindow RFPortStorage CSRPortEventTrace
 ForwardNodes RFPortJointClockLSU RFPortJointNoA LSUIdleHistory.
Module EventReplayLSURead.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples.
Lemma m80213:check_node dictionary lo_module_0_stmt_18511.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Lemma off {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let s:=C.current_values st in
 Store.acc 80153%num s=zeros 3 ->is_zero (Store.acc 80213%num s)=true.
Proof.
 move=> s Idle.
 have [_ E]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m80213)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in E. cbn [L.type_of_fexpr] in E.
 unfold s in Idle |- *.
 rewrite (wire snap _ _ RFJointClockLSU.t80153) Idle in E. rewrite E. reflexivity.
Qed.
Theorem quiet choices inputs start
 (Init:ProtocolRun.initial_run choices inputs start)
 (Along:lo_assumptions_along choices inputs) xs final x past rest:
 RFObservation.logged choices start xs final (x::past) -> samples inputs=cat xs rest ->
 is_zero (Store.acc 80211%num x)=true /\ is_zero (Store.acc 80213%num x)=true.
Proof.
 move=> Log Cut.
 have [p [prev [i [v [Old [X [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Whole:samples inputs=cat p (i::rest) by rewrite Cut Full cat_rcons.
 have Trace:=CSRPortEventTrace.CSRPortEventTrace.execution _ _ _ _ _ Old.
 have [_ [_ SC]]:=RFJointNoA.actual _ _ _ _ _ _ _ _ v Init Along Whole Trace.
 have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed _ _ _ _ _ _ _ _ v Init Along Whole Trace.
 rewrite X. split;first by rewrite SC.
 exact (off (RFStorage.snapshot v) Idle).
Qed.
Print Assumptions quiet.
End EventReplayLSURead.
