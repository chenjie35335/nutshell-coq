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
From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortObservation RFPortProduct
 RFPortJointFlushLine PCPortReference EventPortCommitRegisters CSRPortCommitReady CSRPortResetWarm
 CSRPortPCFlush CSRPortPCPulse CSRPortPCResolved CSRPortPCAdjacency CSRPortPCResolved77 CSRPortPCResolvedViews
 CSRPortPCProtocol CSRPortPCEntry CSRPortPCRedirect.
From NutFixed Require Import CSRPortPCObserved CSRPortPCFuture.
From NutFixed Require Import CSRPortIFUReadyEven CSRPortPCObservedFuture.
Module CSRPortIFUFutureEven.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency
 CSRPortPCEntry.CSRPortPCEntry.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Import CSRPortPCObserved.CSRPortPCObserved.
Import CSRPortPCFuture.CSRPortPCFuture.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Issue:issued choices inputs.
Variable start:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Lemma previous_bit xs rest final u w past:
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (u::w::past) ->
 (observing u \/ lsb (pending (w::past))=false) ->
 lsb (pending past)=false.
Proof.
 move=> Split Log Use.
 have [p [prev [i [uv [Tail [U [P _]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [wv [Old [W [Q _]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Tail.
 subst u w.
 have Live:fires (lane_store wv)=true \/ lsb (pending past)=false.
 { case:Use=>[[Checker|Commit]|Even].
   - left. by rewrite -(proj2 (pulse wv uv)) Checker.
   - left. by rewrite -(proj1 (pulse wv uv)).
   - cbn [pending] in Even. case:(fires (lane_store wv)) Even;auto. }
 case:Live=>[Live|Done];last exact Done.
 destruct past as [|x past].
 - have Same:=proj2 (CSRPortPCResolved77.CSRPortPCResolved77.base _ _ _ _ _ Old Logic.eq_refl).
   subst prev1. by rewrite (idle wv _ Init) in Live.
 have [r [prev2 [k [xv [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old. subst x.
 have Cut:samples inputs=cat q (j::i::rest) by rewrite Split P Q -!cats1 -!catA.
 have Ready:=entry xv wv uv Live.
 have Eq:=history _ _ _ _ _ _ Issue Init Old _ Cut Ready.
 have Aligned:=CSRPortIFUReadyEven.CSRPortIFUReadyEven.history _ _ _ _ _ _ _ Run Init Old _ Cut Ready.
 by rewrite -Eq.
Qed.
Lemma earlier_bit u past middle:
 forall xs rest final newest, samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (newest::(middle++u::past)) ->
 (observing newest \/ lsb (pending (middle++u::past))=false) ->
 lsb (pending past)=false.
Proof.
 induction middle as [|v middle IH];move=> xs rest final newest Split Log Use.
 - exact (previous_bit _ _ _ _ _ _ Split Log Use).
 have Even:=previous_bit _ _ _ newest v (middle++u::past) Split Log Use.
 have [p [prev [i [uv [Tail [_ [P _]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 have Cut:samples inputs=cat p (i::rest) by rewrite Split P -cats1 -catA.
 exact (IH _ _ _ v Cut Tail (or_intror Even)).
Qed.
Theorem effective u w x past:
 fires w=true -> later choices inputs start (u::w::x::past) ->
 lsb (next w (x::past))=false.
Proof.
 move=> Live [xs [rest [final [newest [middle [Split [Log On]]]]]]].
 have E:=earlier_bit u (w::x::past) middle _ _ _ _ Split Log (or_introl On).
 by cbn [pending] in E; rewrite Live in E.
Qed.
End Run.
Print Assumptions effective.
End CSRPortIFUFutureEven.
