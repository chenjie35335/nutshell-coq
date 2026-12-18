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
From NutFixed Require Import CSRPortPCIBFEven CSRPortPCIBFPorts CSRPortPCIBFPhase CSRPortPCIBFGo ActualEdgeSnapshot.
Module CSRPortPCIBFEvenHistory.
Import CSRPortPCIBFPorts.CSRPortPCIBFPorts CSRPortPCIBFMode.CSRPortPCIBFMode
 CSRPortPCIBFPhase.CSRPortPCIBFPhase CSRPortPCIBFGo.CSRPortPCIBFGo
 CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCIBFStep.CSRPortPCIBFStep.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIBFBridge.CSRPortPCIBFBridge CSRPortPCProtocol.CSRPortPCProtocol.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition saved y:=forall m, Store.acc 86762%num y=code m -> here m=false ->
 lsb (Store.acc 86756%num y)=false.
Lemma cold_word y:Store.acc 86762%num y=code Idle ->saved y.
Proof.
 move=> I m M. have D:=distinguish _ _ (Logic.eq_trans (Logic.eq_sym M) I).
 subst m. discriminate.
Qed.
Lemma capture choices phase prior sample states (v:edge_view choices phase prior sample states) m y:
 let x:=lane_store v in Store.acc 86762%num x=code m -> clear x=false ->
 transfer m x y ->saved x ->saved y.
Proof.
 move=> x M Clean [Next [_ [Stored _]]] Past n New Lag.
 have Same:=distinguish _ _ (Logic.eq_trans (Logic.eq_sym New) Next). subst n.
 rewrite Stored /put CSRPortPCIBFEven.CSRPortPCIBFEven.bottom.
 case Here:(here m).
 - case Cross:(jumping x || special x).
   + have Q:=CSRPortPCIBFEven.CSRPortPCIBFEven.normal v m M Here Clean (or_introl Cross).
     destruct m;try discriminate Here;cbn [save];by rewrite Cross.
   + have D:=negbT Cross. rewrite negb_or in D. have [J S0]:=andP D.
     destruct m;try discriminate Here;cbn [evolve] in Lag; unfold ordinary in Lag;
     rewrite (negbTE J) (negbTE S0) in Lag;case:(more x) Lag;case:(finish x);discriminate.
 have Low:=Past m M Here. destruct m;try discriminate Here;exact Low.
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Theorem retained start past:
 ProtocolRun.initial_run choices inputs start ->
 forall xs final rest y,samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::past) -> cold y=false ->saved y.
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
 - exact (cold_word _ (CSRPortPCIBFFlush.CSRPortPCIBFFlush.idle v w Bit (or_introl Cold))).
 case Clear:(clear (lane_store v)).
 - exact (cold_word _ (CSRPortPCIBFFlush.CSRPortPCIBFFlush.idle v w Bit (or_intror Clear))).
 have [m Mode]:=CSRPortPCIBFMode.CSRPortPCIBFMode.actual v _ _ _ _ Init Old.
 have Carry:=CSRPortPCIBFStep.CSRPortPCIBFStep.observed v w m Bit Cold Clear Mode.
 exact (capture _ _ _ _ _ v m _ Mode Clear Carry (IH _ _ _ _ CY Tail Cold)).
Qed.
Theorem aligned start xs final rest x past:
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (x::past) ->
 cold x=false ->clear x=false ->fire x=true ->lsb (Store.acc 86767%num x)=false.
Proof.
 move=> Init Split Log Low Clean Fire.
 have Saved:=retained start past Init _ _ _ _ Split Log Low.
 have [p [prev [i [v [Old [X [P Eval]]]]]]]:=peel _ _ _ _ _ _ Log.
 subst x. have [m Mode]:=CSRPortPCIBFMode.CSRPortPCIBFMode.actual v _ _ _ _ Init Old.
 case Here:(here m).
 - exact (CSRPortPCIBFEven.CSRPortPCIBFEven.normal v m Mode Here Clean (or_intror Fire)).
 have E:=Saved m Mode Here.
 have PC:=current_pc (ActualEdgeSnapshot.snap v) m Mode Clean.
 unfold lane_store in E |- *. rewrite PC /put CSRPortPCIBFEven.CSRPortPCIBFEven.bottom.
 destruct m;try discriminate Here;exact E.
Qed.
End Run.
Print Assumptions aligned.
End CSRPortPCIBFEvenHistory.
