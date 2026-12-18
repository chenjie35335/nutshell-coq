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
 CSRPortPCClock CSRPortPCFIFO CSRPortPCResolved77 CSRPortPCFetchWalk CSRPortPCFetchResponse CSRPortPCFetchFrontier.
Module CSRPortPCFetchTrace.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCFetchFrontier.CSRPortPCFetchFrontier
 CSRPortPCFetchWalk.CSRPortPCFetchWalk CSRPortPCProtocol.CSRPortPCProtocol.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma across (a b:seq Store.t) old:List.In old (cat a b) ->List.In old a \/ List.In old b.
Proof.
 induction a as [|x a IH];first by right.
 move=> [E|M];first by left;left.
 have [I0|I1]:=IH M;first by left;right.
 by right.
Qed.
Lemma origin past old :List.In old (pending past) ->
 exists later earlier,past=cat later (old::earlier) /\ cold old=false /\ clear old=false /\ enq old=true.
Proof.
 induction past as [|x past IH];first by [].
 cbn [pending]. case Step:(cold x || clear x);first by [].
 move/(across _ _ _)=>[Old|Last].
 - have Keep:List.In old (pending past).
   { case:(deq x) in Old;last exact Old.
     destruct (pending past);first by [].
     by right. }
   have [later [earlier [Eq Valid]]]:=IH Keep.
   exists (x::later),earlier. by rewrite Eq.
 - case Accept:(enq x) in Last;last by [].
   destruct Last as [Eq|Impossible];last by [].
   have Both:=negbT Step. rewrite negb_or in Both. have [A B]:=andP Both.
   subst old. exists [::],past. exact (conj Logic.eq_refl (conj (negbTE A) (conj (negbTE B) Accept))).
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Theorem retained start past:
 ProtocolRun.initial_run choices inputs start ->
 forall xs final rest y,samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::past) -> represented past y.
Proof.
 move=> Init. induction past as [|x past IH];move=> xs final rest y Split Log.
 - have [p [prev [i [v [Tail [Value _]]]]]]:=peel _ _ _ _ _ _ Log.
   subst y. have Old:=proj2 (CSRPortPCResolved77.CSRPortPCResolved77.base _ _ _ _ _ Tail Logic.eq_refl).
   subst prev.
   exact (init v _ Init).
 have [q [mid [j [w [Tail [Y [Q _]]]]]]]:=peel _ _ _ _ _ _ Log.
 have [p [prev [i [v [Old [X [P Eval]]]]]]]:=peel _ _ _ _ _ _ Tail.
 have CY:samples inputs=cat q (j::rest) by rewrite Split Q -cats1 -catA.
 have CX:samples inputs=cat p (i::j::rest) by rewrite CY P -cats1 -catA.
 subst x y.
 have Reset:=CSRPortPCClock.CSRPortPCClock.reset v _ _ _ _ Run CX Eval.
 have Bit:Store.acc 2%num (lane_store v)=[::cold (lane_store v)]
   by rewrite /cold Reset;case:(size p==0).
 exact (advance v w _ Bit (IH _ _ _ _ CY Tail)).
Qed.
End Run.
Print Assumptions retained.
End CSRPortPCFetchTrace.
