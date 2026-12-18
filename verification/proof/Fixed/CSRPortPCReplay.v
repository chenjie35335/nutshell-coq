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
Module CSRPortPCReplay.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCSpan.CSRPortPCSpan CSRPortPCFrame.CSRPortPCFrame
 CSRPortPCProtocol.CSRPortPCProtocol.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition line choices inputs :=
 forall start xs final x past rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (x::past) ->
 cold x=false -> clear x=false -> push x=true -> tip past=front x.
Definition linked stores:=
 if stores is x::past then CSRPortPCSpan.CSRPortPCSpan.valid x past else True.
Section Trace.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Source:line choices inputs.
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
   change (CSRPortPCSpan.CSRPortPCSpan.valid (lane_store w) [::]).
   move=> _. change (base (lane_store w) [::]=boot).
   unfold base,occupied. rewrite (CSRPortPCClock.CSRPortPCClock.initial_bit w _ Init).
   change (CSRPortPCAdjacency.CSRPortPCAdjacency.pending [::lane_store w]=boot).
   cbn [CSRPortPCAdjacency.CSRPortPCAdjacency.pending].
   by rewrite (CSRPortPCObserved.CSRPortPCObserved.idle w _ Init).
 have Here:=RFObservation.append _ _ _ _ _ _ _ _ Tail Eval (view_root w).
 have [Gates Bus]:=CSRPortPCEdges.CSRPortPCEdges.pair _ _ _ _ _ _ _ _ _ _ Run Init Split Here.
 exact (preserve x (lane_store w) past (IH _ Cut) Gates Bus (Source _ _ _ _ _ _ Init Cut Tail)).
Qed.
Theorem issued:CSRPortPCEntry.CSRPortPCEntry.issued choices inputs.
Proof.
 move=> start xs final y x past rest Init Split Log _.
 have [Gates Bus]:=CSRPortPCEdges.CSRPortPCEdges.pair _ _ _ _ _ _ _ _ _ _ Run Init Split Log.
 have [p [prev [i [w [Tail [_ [P _]]]]]]]:=peel _ _ _ _ _ _ Log.
 have Cut:samples inputs=cat p (i::rest) by rewrite Split P -cats1 -catA.
 exact (dispatch x y past (links _ _ _ _ Init Tail _ Cut) Gates Bus).
Qed.
Theorem assertion77 :
 CSRPortPCObserved.CSRPortPCObserved.execute choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_10_77 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 exact (CSRPortPCObserved.CSRPortPCObserved.assertion77 _ _ _ Run issued).
Qed.
End Trace.
Print Assumptions issued.
Print Assumptions assertion77.
End CSRPortPCReplay.
