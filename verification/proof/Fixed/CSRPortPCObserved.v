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
Module CSRPortPCObserved.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency
 CSRPortPCEntry.CSRPortPCEntry.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma entry {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2) :
 fires (lane_store w)=true -> ready (lane_store v).
Proof.
 move=> Active. have Z:=proj1 (pulse w u). rewrite Active in Z.
 have [En Fl]:=CSRPortCommitReady.CSRPortCommitReady.transfer v w u Z.
 have snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have [A B]:=RFJointFlushLine.both snap.
 unfold lane_store in En,Fl. unfold ready,lane_store. split.
 - rewrite (path_value snap _ _ _ _ EventPortCommit.EventPortCommit.entry) in En.
   apply (EventPortCommit.EventPortCommit.unfit (Fuint 1)). by rewrite En.
 rewrite (path_value snap _ _ _ _ CSRPortPCFlush.CSRPortPCFlush.redirect)
   -(path_value snap _ _ _ _ RFJointFlushLine.p81799).
 rewrite A Fl in B. by case:(is_zero (Store.acc 81799%num (C.current_values (view_state v)))) B.
Qed.
Lemma idle {choices p start i states} (w:edge_view choices p start i states) sample:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true=Some start ->
 fires (lane_store w)=false.
Proof.
 move=> Init.
 have [st [Root [_ Zero]]]:=CSRPortResetWarm.CSRPortResetWarm.initial choices _ _ EventPortCommitRegisters.EventPortCommitRegisters.ValidWB Init.
 have Eq:=EventPortCommitRegisters.EventPortCommitRegisters.carry w EventPortCommitRegisters.EventPortCommitRegisters.ValidWB _ Root.
 have Off:Store.acc 7568%num (C.current_values (view_state w))=[::false]:=Logic.eq_trans Eq Zero.
 unfold fires,lane_store.
 by rewrite (path_value (ActualEdgeSnapshot.ActualEdgeSnapshot.snap w) _ _ _ _ RFJointFlushLine.p8321) Off andbF.
Qed.
Definition step x u :=
 let npc:=CSRPortPCRedirect.CSRPortPCRedirect.execute x in
 if is_zero (Store.acc 19315%num u) then
   if is_zero (Store.acc 19530%num u) then C.fit (Fuint 64) (Store.acc 19528%num u)=npc
   else PCPortReference.PCPortReference.sequential (Store.acc 19147%num u) u=npc
 else C.fit (Fuint 64) (Store.acc 19314%num u)=npc.
Definition execute choices inputs:=
 forall start xs final u w x past rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 ordered (w::x::past) -> fires w=true -> rest<>[::] -> step x u.
Theorem derive choices inputs:
 issued choices inputs -> execute choices inputs ->
 CSRPortPCProtocol.CSRPortPCProtocol.source choices inputs.
Proof.
 move=> Issue Rule start xs final u w prior rest Init Split Log A B Live.
 have [p [prev [i [uv [Tail [U [P _]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [wv [Old [W [Q _]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Tail.
 subst u w. destruct prior as [|x past].
 - have Same:=proj2 (CSRPortPCResolved77.CSRPortPCResolved77.base _ _ _ _ _ Old Logic.eq_refl).
   subst prev1. by rewrite (idle wv _ Init) in Live.
 have [r [prev2 [k [xv [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old. subst x.
 have Cut:samples inputs=cat q (j::i::rest) by rewrite Split P Q -!cats1 -!catA.
 have IH:=history _ _ _ _ _ _ Issue Init Old _ Cut.
 split.
 - rewrite /head (CSRPortPCResolvedViews.CSRPortPCResolvedViews.back xv wv uv (negbTE (Logic.eq_trans (proj1 (pulse wv uv)) Live))).
   exact (Logic.eq_sym (IH (entry xv wv uv Live))).
 move=> Ordered More.
 have [PC _]:=CSRPortPCResolvedViews.CSRPortPCResolvedViews.aligned _ _ _ _ _ _ _ Log Ordered.
 have Step:=Rule _ _ _ _ _ _ _ _ Init Split Log Ordered Live More.
 unfold step in Step. rewrite PC in Step.
 unfold control. rewrite (CSRPortPCRedirect.CSRPortPCRedirect.observed xv wv uv past Live). exact Step.
Qed.
Theorem assertion77 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 issued choices inputs -> execute choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_10_77 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Issued Exec.
 exact (CSRPortPCProtocol.CSRPortPCProtocol.assertion77 _ _ _ Run (derive _ _ Issued Exec)).
Qed.
Print Assumptions assertion77.
End CSRPortPCObserved.
