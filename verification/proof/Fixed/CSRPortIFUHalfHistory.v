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
From NutFixed Require Import CSRPortIFUCrossState CSRPortIFUAlignment CSRPortIFUPop
 CSRPortPCFetchTrace CSRPortPCIBFGo CSRPortPCIBFPorts.
From NutFixed Require Import CSRPortIFUHalf CSRPortIFUHalfStep CSRPortIFUSequenceProof CSRPortIFUOrdered
 CSRPortIFUChain CSRPortIFURequests CSRPortIFUStableHistory.
Module CSRPortIFUHalfHistory.
Import CSRPortIFUCrossState.CSRPortIFUCrossState CSRPortPCIBFPulse.CSRPortPCIBFPulse.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIBFBridge.CSRPortPCIBFBridge CSRPortPCProtocol.CSRPortPCProtocol.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Import CSRPortPCIBFMode.CSRPortPCIBFMode CSRPortIFUHalf.CSRPortIFUHalf.
Lemma idle y past:Store.acc 86762%num y=code Idle -> valid y past.
Proof. move=> Eq m M. rewrite Eq in M. destruct m;try discriminate M;exact I. Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Watch:CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs.
Theorem ready_at start xs final x past rest:
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (x::past) -> ready x past.
Proof.
 move=> Init Split Log Hit.
 have Rep:=CSRPortPCFetchTrace.CSRPortPCFetchTrace.retained _ _ _ Run _ _ Init _ _ _ _ Split Log.
 have [p [prev [i [v [Tail [X [P Eval]]]]]]]:=peel _ _ _ _ _ _ Log. subst x.
 have CX:samples inputs=cat p (i::rest) by rewrite Split P -cats1 -catA.
 have [Prior [_ Eq]]:=CSRPortIFUOrdered.CSRPortIFUOrdered.link v past
   (CSRPortIFUOrdered.CSRPortIFUOrdered.history _ _ _ Run Watch _ _ Init _ _ _ CX Tail).
 have On:=CSRPortIFUChain.CSRPortIFUChain.front v _ Rep Eq Hit.
 exact (conj (CSRPortIFURequests.CSRPortIFURequests.front _ _ Prior On) On).
Qed.
Theorem retained start past:
 ProtocolRun.initial_run choices inputs start ->
 forall xs final rest y,samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::past) -> cold y=false ->valid y past.
Proof.
 move=> Init. induction past as [|x past IH];move=> xs final rest y Split Log Low.
 - have [p [prev [i [v [Tail [Value [Cut Eval]]]]]]]:=peel _ _ _ _ _ _ Log.
   have Old:=proj1 (CSRPortPCResolved77.CSRPortPCResolved77.base _ _ _ _ _ Tail Logic.eq_refl).
   have C0:samples inputs=cat p (i::rest) by rewrite Split Cut -cats1 -catA.
   have Reset:=CSRPortPCClock.CSRPortPCClock.reset v _ _ _ _ Run C0 Eval.
   by rewrite Value /cold Reset Old in Low.
 have [q [mid [j [w [Tail [Y [Q _]]]]]]]:=peel _ _ _ _ _ _ Log.
 have [p [prev [i [v [Old [X [P Eval]]]]]]]:=peel _ _ _ _ _ _ Tail.
 have CY:samples inputs=cat q (j::rest) by rewrite Split Q -cats1 -catA.
 have CX:samples inputs=cat p (i::j::rest) by rewrite CY P -cats1 -catA.
 subst x y.
 have Reset:=CSRPortPCClock.CSRPortPCClock.reset v _ _ _ _ Run CX Eval.
 have Bit:Store.acc 2%num (lane_store v)=[::cold (lane_store v)]
   by rewrite /cold Reset;case:(size p==0).
 case Cold:(cold (lane_store v)).
 - exact (idle _ _ (CSRPortPCIBFFlush.CSRPortPCIBFFlush.idle v w Bit (or_introl Cold))).
 case Clear:(clear (lane_store v)).
 - exact (idle _ _ (CSRPortPCIBFFlush.CSRPortPCIBFFlush.idle v w Bit (or_intror Clear))).
 have [m Mode]:=CSRPortPCIBFMode.CSRPortPCIBFMode.actual v _ _ _ _ Init Old.
 have Carry:=CSRPortPCIBFStep.CSRPortPCIBFStep.observed v w m Bit Cold Clear Mode.
 have Rep:=CSRPortPCFetchTrace.CSRPortPCFetchTrace.retained _ _ _ Run _ _ Init _ _ _ _ CY Tail.
 have [h [t [b [At _]]]]:=Rep.
 have Route:=CSRPortIFUPop.CSRPortIFUPop.pop v _ _ _ _ Mode Clear At.
 have Safe:CSRPortIFUHalf.CSRPortIFUHalf.safe (lane_store v) past :=
   conj Cold (conj Clear (ready_at _ _ _ _ _ _ Init CY Tail)).
 have Seq:CSRPortPCIBFGo.CSRPortPCIBFGo.here m=true ->CSRPortIFUHalfStep.CSRPortIFUHalfStep.sequential (lane_store v).
 { move=> Here Cross D.
   have Neg:=CSRPortIFUSequenceProof.CSRPortIFUSequenceProof.accepted
     _ _ _ _ _ _ _ _ _ _ Run Watch Init CY Tail Mode Here Clear Cross D.
   apply/eqP. by apply/negPn/negP=> /eqP Contra;apply Neg. }
 exact (CSRPortIFUHalfStep.CSRPortIFUHalfStep.step v m past Mode Safe Route (IH _ _ _ _ CY Tail Cold m Mode)
   _ Seq Carry).
Qed.
End Run.
Print Assumptions retained.
End CSRPortIFUHalfHistory.
