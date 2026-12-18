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
From NutFixed Require Import TLBExecution RFPortObservation CSRPortPCProtocol CSRPortPCResolved77 CSRPortPCObserved
 CSRPortPCFIFO CSRPortPCSpan CSRPortPCEntry CSRPortPCFrame CSRPortPCClock CSRPortPCEdges
 CSRPortPCResolved CSRPortPCAdjacency CSRPortPCPulse.
From NutFixed Require Import CSRPortPCToken CSRPortPCSeat CSRPortPCIntake CSRPortPCIntakeSpan
 CSRPortPCIntakeStep CSRPortPCFetchSuffix.
Module CSRPortPCSelected.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCSpan.CSRPortPCSpan CSRPortPCFrame.CSRPortPCFrame
 CSRPortPCProtocol.CSRPortPCProtocol.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Import CSRPortPCToken.CSRPortPCToken CSRPortPCSeat.CSRPortPCSeat CSRPortPCIntakeSpan.CSRPortPCIntakeSpan.
Definition selected y x past src pre:=
 CSRPortPCEntry.CSRPortPCEntry.ready y /\ pop x=true /\ clean x /\
 exists p after before post,
 walk past=Some(p,true)::behead (walk past) /\
 past=after++p::before /\ all clean after /\ clean p /\ push p=true /\
 before=post++src::pre /\ all stalled post /\ fresh src /\ CSRPortPCIntake.CSRPortPCIntake.take_in src=true.
Definition usable choices inputs:=
 forall start xs final y x past rest src pre,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::x::past) ->
 selected y x past src pre -> end_pc pre=address src.
Definition linked stores:=
 if stores is x::past then tracked x past else True.
Section Trace.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.

Theorem links start xs final stores:
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs final stores ->
 forall rest,samples inputs=cat xs rest -> linked stores.
Proof.
 move=> Init Log. induction Log as [|p prev prior i states st Tail IH Eval Root].
 - move=> _ _. exact Logic.I.
 move=> rest Split.
 have Cut:samples inputs=cat p (i::rest) by rewrite Split -cats1 -catA.
 have [w _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root w) in Root. have E:=Some_inj Root. subst st.
 destruct prior as [|x past].
 - have Old:=proj2 (CSRPortPCResolved77.CSRPortPCResolved77.base _ _ _ _ _ Tail Logic.eq_refl).
   subst prev.
   change (tracked (lane_store w) [::]).
   move=> _. change (base (lane_store w) [::]=boot).
   unfold base,occupied. rewrite (CSRPortPCClock.CSRPortPCClock.initial_bit w _ Init).
   change (CSRPortPCAdjacency.CSRPortPCAdjacency.pending [::lane_store w]=boot).
   cbn [CSRPortPCAdjacency.CSRPortPCAdjacency.pending].
   by rewrite (CSRPortPCObserved.CSRPortPCObserved.idle w _ Init).
 have Here:=RFObservation.append _ _ _ _ _ _ _ _ Tail Eval (view_root w).
 have [Gates Bus]:=CSRPortPCEdges.CSRPortPCEdges.pair _ _ _ _ _ _ _ _ _ _ Run Init Split Here.
 exact (CSRPortPCToken.CSRPortPCToken.advance x (lane_store w) past (IH _ Cut) Gates Bus).
Qed.
Theorem commands start past:
 ProtocolRun.initial_run choices inputs start ->
 forall xs final rest,samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final past -> holds past.
Proof.
 move=> Init. induction past as [|x past IH];move=> xs final rest Split Log;first reflexivity.
 have [p [prev [i [w [Tail [V [P Eval]]]]]]]:=peel _ _ _ _ _ _ Log.
 have Cut:samples inputs=cat p (i::rest) by rewrite Split P -cats1 -catA.
 subst x.
 have Reset:=CSRPortPCClock.CSRPortPCClock.reset w _ _ _ _ Run Cut Eval.
 have Bit:Store.acc 2%num (lane_store w)=[::cold (lane_store w)]
   by rewrite /cold Reset;case:(size p==0).
 have [Out Step]:=CSRPortPCIntakeStep.CSRPortPCIntakeStep.step w _ _ _ _ Init Tail Bit.
 exact (CSRPortPCSeat.CSRPortPCSeat.advance _ _ (IH _ _ _ Cut Tail) Out Step).
Qed.
Theorem seat start xs final x past rest:
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (x::past) ->
 push x=true -> seen x past.
Proof.
 move=> Init Split Log Push.
 have [p [prev [i [w [Tail [V [P Eval]]]]]]]:=peel _ _ _ _ _ _ Log.
 have Cut:samples inputs=cat p (i::rest) by rewrite Split P -cats1 -catA.
 subst x.
 have Reset:=CSRPortPCClock.CSRPortPCClock.reset w _ _ _ _ Run Cut Eval.
 have Bit:Store.acc 2%num (lane_store w)=[::cold (lane_store w)]
   by rewrite /cold Reset;case:(size p==0).
 have [Out _]:=CSRPortPCIntakeStep.CSRPortPCIntakeStep.step w _ _ _ _ Init Tail Bit.
 exact (arrive _ _ (commands _ _ Init _ _ _ Cut Tail) Out Push).
Qed.
Theorem issued:usable choices inputs ->CSRPortPCEntry.CSRPortPCEntry.issued choices inputs.
Proof.
 move=> Source start xs final y x past rest Init Split Log _.
 have [Gates Bus]:=CSRPortPCEdges.CSRPortPCEdges.pair _ _ _ _ _ _ _ _ _ _ Run Init Split Log.
 have [p [prev [i [w [Tail [_ [P _]]]]]]]:=peel _ _ _ _ _ _ Log.
 have Cut:samples inputs=cat p (i::rest) by rewrite Split P -cats1 -catA.
 apply (CSRPortPCToken.CSRPortPCToken.dispatch x y past (links _ _ _ _ Init Tail _ Cut) Gates Bus).
 move=> Ready Pop Clean pkt Queue [after [before [Slice [Nil [Ok [Push Eq]]]]]].
 have History:=Tail. rewrite Slice in History.
 have [q [st [r [Left Old]]]]:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.suffix
   _ _ _ (pkt::before) (x::after) _ _ _ Cut History.
 have [src [[pre [post [Path [Quiet [Live [Fired Target]]]]]] PC]]:=seat _ _ _ _ _ _ Init Left Old Push.
 have Seen:selected y x past src pre.
 { split;first exact Ready. split;first exact Pop. split;first exact Clean.
   exists pkt,after,before,post. exact (conj Queue (conj Slice (conj Nil (conj Ok (conj Push
     (conj Path (conj Quiet (conj Live Fired)))))))). }
 rewrite Eq PC Target. exact (Source _ _ _ _ _ _ _ _ _ Init Split Log Seen).
Qed.
End Trace.
Print Assumptions issued.
End CSRPortPCSelected.
