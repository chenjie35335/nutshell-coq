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
From NutFixed Require Import CSRPortPCIBFTrace CSRPortIFUOrdered CSRPortIFUFire CSRPortIFUAlignment
 CSRPortIFUStableHistory CSRPortIFUPop CSRPortPCFetchTrace CSRPortPCFetchFrontier
 CSRPortPCFetchWalk CSRPortPCFetchSuffix CSRPortPCIBFGo.
From NutFixed Require Import CSRPortPCIBFPhase CSRPortPCIntakeSpan.
Module CSRPortIFULatest.
Import CSRPortIFUAlignment.CSRPortIFUAlignment CSRPortPCIBFPulse.CSRPortPCIBFPulse.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIBFBridge.CSRPortPCIBFBridge CSRPortPCProtocol.CSRPortPCProtocol.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Fixpoint latest (past:seq Store.t):Prop:=
 if past is x::older then if cold x || clear x then True
 else if fire x then forall m,Store.acc 86762%num x=CSRPortPCIBFMode.CSRPortPCIBFMode.code m ->
     CSRPortIFUFire.CSRPortIFUFire.fragments m x
 else latest older
 else True.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Traps:CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs.

Theorem retained start past:
 ProtocolRun.initial_run choices inputs start ->
 forall xs final rest y,samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::past) -> cold y=false ->latest past ->aligned y past.
Proof.
 move=> Init. induction past as [|x past IH];move=> xs final rest y Split Log Low Recent.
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
 - exact (restart v _ _ (CSRPortPCIBFFlush.CSRPortPCIBFFlush.idle v w Bit (or_introl Cold)) (or_introl Cold)).
 case Clear:(clear (lane_store v)).
 - exact (restart v _ _ (CSRPortPCIBFFlush.CSRPortPCIBFFlush.idle v w Bit (or_intror Clear)) (or_intror Clear)).
 have [m Mode]:=CSRPortPCIBFMode.CSRPortPCIBFMode.actual v _ _ _ _ Init Old.
 have Carry:=CSRPortPCIBFStep.CSRPortPCIBFStep.observed v w m Bit Cold Clear Mode.
 have Rep:=CSRPortPCFetchTrace.CSRPortPCFetchTrace.retained _ _ _ Run _ _ Init _ _ _ _ CY Tail.
 have [h [t [b [At _]]]]:=Rep.
 have Route:=CSRPortIFUPop.CSRPortIFUPop.pop v _ _ _ _ Mode Clear At.
 move=> n New. have Same:=distinguish _ _ (Logic.eq_trans (Logic.eq_sym New) (proj1 Carry)). subst n.
 cbn [latest] in Recent. rewrite Cold Clear in Recent.
 case Fire:(fire (lane_store v)) in Recent |- *.
 - have Live:=proj1 (CSRPortPCIBFGo.CSRPortPCIBFGo.enabled (ActualEdgeSnapshot.snap v) Fire).
   have Head:=CSRPortIFUOrdered.CSRPortIFUOrdered.head _ _ _ Run Traps _ _ _ _ _ _ Init CY Tail Live.
   have [old [rest0 [_ Both]]]:=CSRPortPCFetchWalk.CSRPortPCFetchWalk.read v _ Rep Live.
   have Size:size (Store.acc 81781%num (lane_store v))= 39.
   { have First:=f_equal (@fst bits bits) Both. cbn [fst CSRPortPCFetchWalk.CSRPortPCFetchWalk.payload] in First.
     by rewrite First /CSRPortPCFetchWalk.CSRPortPCFetchWalk.key ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
   exact (CSRPortIFUFire.CSRPortIFUFire.step v _ _ _ Mode Cold Clear Fire Carry Route
     (Recent m Mode) Head Size).
 exact (idle_step _ _ _ _ Cold Clear Fire (IH _ _ _ _ CY Tail Cold Recent) Mode Carry Route).
Qed.
Theorem requests start xs final x past rest:
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (x::past) ->
 latest past -> fresh x past.
Proof.
 move=> Init Split Log Recent m Mode Here Warm Clean Need.
 have Prior:=retained _ _ Init _ _ _ _ Split Log Warm Recent.
 have [p [prev [i [v [Tail [X _]]]]]]:=peel _ _ _ _ _ _ Log. subst x.
 have On:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.requested v Need.
 have Head:=CSRPortIFUOrdered.CSRPortIFUOrdered.head _ _ _ Run Traps _ _ _ _ _ _ Init Split Log On.
 exact (use _ _ Prior (fun _=>Head) m Mode Here Warm Clean Need).
Qed.
Theorem delayed start past:
 ProtocolRun.initial_run choices inputs start ->
 forall xs final rest y,samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::past) -> latest past -> later y past.
Proof.
 move=> Init. induction past as [|x past IH];move=> xs final rest y Split Log Recent.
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
 cbn [latest] in Recent. rewrite Cold Clear in Recent.
 case Fire:(fire (lane_store v)) in Recent |- *.
 - move=> n Code Late.
   have Same:=distinguish _ _ (Logic.eq_trans (Logic.eq_sym Code) (proj1 Carry)). subst n.
   case Early:(CSRPortPCIBFGo.CSRPortPCIBFGo.here m).
   + have Trigger:=new_trigger _ _ Early Late.
     have Off:=CSRPortPCIBFGo.CSRPortPCIBFGo.exclusive (ActualEdgeSnapshot.snap v) m Mode Early Clear Trigger.
     by rewrite Fire in Off.
   have Off:=held _ _ Early Late. by rewrite Fire in Off.
 exact (propagate (ActualEdgeSnapshot.snap v) m _ _ Mode (IH _ _ _ _ CY Tail Recent)
   (requests _ _ _ _ _ _ Init CY Tail Recent) Cold Clear Carry).
Qed.
Theorem stream start xs final x past rest:
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (x::past) ->
 latest past -> CSRPortPCIntakeSpan.CSRPortPCIntakeSpan.active x past.
Proof.
 move=> Init Split Log Recent Cold Clear Hit.
 have [p [prev [i [v [Tail [Value _]]]]]]:=peel _ _ _ _ _ _ Log.
 subst x.
 have [m Mode]:=CSRPortPCIBFMode.CSRPortPCIBFMode.actual v _ _ _ _ Init Tail.
 have Enabled:need (lane_store v)=true by rewrite /need /CSRPortPCIBFPulse.CSRPortPCIBFPulse.fire Hit.
 exact (delivery (ActualEdgeSnapshot.snap v) m _ Mode (delayed _ _ Init _ _ _ _ Split Log Recent)
   (requests _ _ _ _ _ _ Init Split Log Recent) Cold Clear Enabled).
Qed.
End Run.
Print Assumptions stream.
End CSRPortIFULatest.
