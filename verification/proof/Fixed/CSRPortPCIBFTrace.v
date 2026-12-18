From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortObservation CSRPortPCProtocol
 CSRPortPCIBFCells CSRPortPCIBFFlush CSRPortPCIBFMode CSRPortPCIBFBridge CSRPortPCIBFStep
 CSRPortPCClock CSRPortPCIntake CSRPortPCIntakeReplay CSRPortPCIBFPulse CSRPortPCFIFO
 CSRPortPCResolved77 CSRPortPCReplay CSRPortPCObserved.
Module CSRPortPCIBFTrace.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIBFBridge.CSRPortPCIBFBridge CSRPortPCProtocol.CSRPortPCProtocol.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition requests choices inputs:=
 forall start xs final x past rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (x::past) ->
 fresh x past.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Packets:requests choices inputs.
Theorem retained start past:
 ProtocolRun.initial_run choices inputs start ->
 forall xs final rest y,samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::past) -> later y past.
Proof.
 move=> Init. induction past as [|x past IH];move=> xs final rest y Split Log.
 - have [p [prev [i [v [Tail [Value _]]]]]]:=peel _ _ _ _ _ _ Log.
   subst y. have Old:=proj2 (CSRPortPCResolved77.CSRPortPCResolved77.base _ _ _ _ _ Tail Logic.eq_refl).
   subst prev.
   have [st [Root W]]:=CSRPortPCIBFCells.CSRPortPCIBFCells.initial _ _ _
    CSRPortPCIBFCells.CSRPortPCIBFCells.Phase Init.
   apply reset. exact (Logic.eq_trans (CSRPortPCIBFCells.CSRPortPCIBFCells.carry v CSRPortPCIBFCells.CSRPortPCIBFCells.Phase _ Root) W).
 have [q [mid [j [w [Tail [Y [Q _]]]]]]]:=peel _ _ _ _ _ _ Log.
 have [p [prev [i [v [Old [X [P Eval]]]]]]]:=peel _ _ _ _ _ _ Tail.
 have CY:samples inputs=cat q (j::rest) by rewrite Split Q -cats1 -catA.
 have CX:samples inputs=cat p (i::j::rest) by rewrite CY P -cats1 -catA.
 subst x y.
 have Reset:=CSRPortPCClock.CSRPortPCClock.reset v _ _ _ _ Run CX Eval.
 have Bit:Store.acc 2%num (lane_store v)=[::cold (lane_store v)]
   by rewrite /cold Reset;case:(size p==0).
 case Cold:(cold (lane_store v)).
 - exact (reset _ _ (CSRPortPCIBFFlush.CSRPortPCIBFFlush.idle v w Bit (or_introl Cold))).
 case Clear:(clear (lane_store v)).
 - exact (reset _ _ (CSRPortPCIBFFlush.CSRPortPCIBFFlush.idle v w Bit (or_intror Clear))).
 have [m Mode]:=CSRPortPCIBFMode.CSRPortPCIBFMode.actual v _ _ _ _ Init Old.
 have Carry:=CSRPortPCIBFStep.CSRPortPCIBFStep.observed v w m Bit Cold Clear Mode.
 exact (propagate (ActualEdgeSnapshot.snap v) m _ _ Mode (IH _ _ _ _ CY Tail)
   (Packets _ _ _ _ _ _ Init CY Tail) Cold Clear Carry).
Qed.
Theorem stream:CSRPortPCIntakeReplay.CSRPortPCIntakeReplay.stream choices inputs.
Proof.
 move=> start xs final x past rest Init Split Log Cold Clear Hit.
 have [p [prev [i [v [Tail [Value _]]]]]]:=peel _ _ _ _ _ _ Log.
 subst x.
 have [m Mode]:=CSRPortPCIBFMode.CSRPortPCIBFMode.actual v _ _ _ _ Init Tail.
 have Enabled:need (lane_store v)=true by rewrite /need /CSRPortPCIBFPulse.CSRPortPCIBFPulse.fire Hit.
 exact (delivery (ActualEdgeSnapshot.snap v) m _ Mode (retained _ _ Init _ _ _ _ Split Log)
   (Packets _ _ _ _ _ _ Init Split Log) Cold Clear Enabled).
Qed.
Theorem assertion77:CSRPortPCObserved.CSRPortPCObserved.execute choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_10_77 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 exact (CSRPortPCReplay.CSRPortPCReplay.assertion77 _ _ _ Run
  (CSRPortPCIntakeReplay.CSRPortPCIntakeReplay.derive _ _ _ Run stream)).
Qed.
End Run.
Print Assumptions stream.
Print Assumptions assertion77.
End CSRPortPCIBFTrace.
