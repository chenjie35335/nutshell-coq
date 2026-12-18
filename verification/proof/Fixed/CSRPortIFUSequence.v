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
 CSRPortPCClock CSRPortPCFIFO CSRPortPCResolved77 CSRPortIFUControl CSRPortIFUCursor CSRPortIFUPCCell.
Module CSRPortIFUSequence.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortIFUControl.CSRPortIFUControl CSRPortIFUCursor.CSRPortIFUCursor
 CSRPortIFUPCCell.CSRPortIFUPCCell CSRPortPCProtocol.CSRPortPCProtocol.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Fixpoint cursor (past:seq Store.t) : bits :=
 if past is u::older then
 if cold u then boot else if clear u then fit (Store.acc 8561%num u)
 else if issued u then predicted u else cursor older
 else zeros 39.
Definition idle u:=cold u=false /\ clear u=false /\ issued u=false.
Lemma skipped wait past: List.Forall idle wait ->cursor (wait ++ past)=cursor past.
Proof.
 move=> Old. induction Old as [|x xs [A [B E]] Rest IH];first reflexivity.
 cbn [cat cursor]. by rewrite A B E IH.
Qed.
Lemma fitted x:fit (onward x)=onward x.
Proof.
 unfold onward,current,predicted,fit. case:(cold _);first reflexivity.
 case:(clear x);first exact (fitted_twice 39 (Store.acc 8561%num x)).
 case:(issued x);first exact (fitted_twice 39 (Store.acc 87044%num x)).
 exact (fitted_twice 39 (Store.acc 87051%num x)).
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Theorem retained start past:
 ProtocolRun.initial_run choices inputs start ->
 forall xs final rest y,samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::past) -> current y=cursor past.
Proof.
 move=> Init. induction past as [|x past IH];move=> xs final rest y Split Log.
 - have [p [prev [i [v [Tail [Value _]]]]]]:=peel _ _ _ _ _ _ Log.
   subst y. have Old:=proj2 (CSRPortPCResolved77.CSRPortPCResolved77.base _ _ _ _ _ Tail Logic.eq_refl).
   subst prev.
   have [st [Root Zero]]:=initial _ _ _ Live Init.
   have Eq:=carry v Live st Root. cbn [reg] in Eq,Zero.
   rewrite /current Eq Zero. reflexivity.
 have [q [mid [j [w [Tail [Y [Q _]]]]]]]:=peel _ _ _ _ _ _ Log.
 have [p [prev [i [v [Old [X [P Eval]]]]]]]:=peel _ _ _ _ _ _ Tail.
 have CY:samples inputs=cat q (j::rest) by rewrite Split Q -cats1 -catA.
 have CX:samples inputs=cat p (i::j::rest) by rewrite CY P -cats1 -catA.
 subst x y.
 have Reset:=CSRPortPCClock.CSRPortPCClock.reset v _ _ _ _ Run CX Eval.
 have Bit:Store.acc 2%num (lane_store v)=[::cold (lane_store v)]
   by rewrite /cold Reset;case:(size p==0).
 have Hold:=carry w Live _ (view_root v). cbn [reg] in Hold.
 have Next:current (lane_store w)=onward (lane_store v)
   by rewrite /current Hold (next_pc v Bit) fitted.
 rewrite Next /onward (IH _ _ _ _ CY Tail). reflexivity.
Qed.
Theorem consecutive start xs final rest y past wait src older:
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::past) ->
 past=wait++src::older ->List.Forall idle wait ->
 cold src=false ->clear src=false ->issued src=true ->
 current y=predicted src.
Proof.
 move=> Init Split Log Eq Silent Cold Clear Issue.
 rewrite (retained _ _ Init _ _ _ _ Split Log) Eq (skipped _ _ Silent).
 cbn [cursor]. by rewrite Cold Clear Issue.
Qed.
End Run.
Print Assumptions retained.
Print Assumptions consecutive.
End CSRPortIFUSequence.
