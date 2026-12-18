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
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import ForwardNodes RFPortJointBits RFPortJointFlushLine CSRPortFrontendRoute CSRPortPCFlush.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUTagTypes CSRPortIFUCacheTypes IBF91Cone CSRPortPCFetchFrontier.
From NutFixed Require Import CSRPortIFUReadyTypes.
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFUBranchSteps CSRPortPCIBFForecast CSRPortPCIBFPorts.
From NutFixed Require Import CSRPortIFUBranchAdvance EventPortSignals EventPortDelay PCPortReference.
From NutFixed Require Import CSRPortPCResolved CSRPortPCResolvedViews CSRPortPCSumWidth CSRPortPCActualSize
 RFPortObservation CSRPortPCProtocol CSRPortPCBrIdxLink CSRPortPCBrIdxActual CSRPortIFUActualChoice
 CSRPortPCRedirect CSRPortPCObserved.
From NutFixed Require Import CSRPortPCReadyAdvance CSRPortPCSequential CSRPortPCAmount CSRPortPCSubstitute
 CSRPortPCPlusFour CSRPortPCFixed CSRPortPCPulse.
Module CSRPortPCStride.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows
 ActualFlatEdgeView ActualRegisterLane CSRPortPCResolved.CSRPortPCResolved
 CSRPortIFUActualChoice.CSRPortIFUActualChoice CSRPortPCSumWidth.CSRPortPCSumWidth
 CSRPortPCIBFPorts.CSRPortPCIBFPorts CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance
 CSRPortPCSequential.CSRPortPCSequential CSRPortPCPulse.CSRPortPCPulse.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition four:=CSRPortPCFixed.CSRPortPCFixed.four.
Definition regular x u:=
 is_zero (Store.acc 19315%num u)=true /\ is_zero (Store.acc 19530%num u)=false /\
 (linear x \/ four x=true).
Definition amount x:=if four x then false else small x.
Definition compatible x u:=canonical (CSRPortPCSequential.CSRPortPCSequential.advance u) /\
 (if four x then is_zero (Store.acc 75730%num u)=false ->small x=false
  else is_zero (Store.acc 75730%num u)=true ->small x=false).
Lemma condition {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2):
 let x:=lane_store v in let z:=lane_store u in
 is_zero (Store.acc 11610%num z)=false ->
 (is_zero (Store.acc 19533%num z)=amount x <->
 (if four x then is_zero (Store.acc 75730%num z)=false ->small x=false
  else is_zero (Store.acc 75730%num z)=true ->small x=false)).
Proof.
 move=> x z Live. unfold amount. case:(four x);last exact (CSRPortPCSubstitute.CSRPortPCSubstitute.actual v w u Live).
 case Status:(is_zero (Store.acc 75730%num z)).
 - have Snap:=ActualEdgeSnapshot.snap u.
   have Eq:=CSRPortPCSubstitute.CSRPortPCSubstitute.substituted Snap Live Status.
   unfold z,lane_store. rewrite (CSRPortPCActualSize.CSRPortPCActualSize.size_bit Snap) Eq.
   split;first by move=> _ D;discriminate D. by move=> _.
 have E:is_zero (Store.acc 19533%num z)=small x:=CSRPortPCActualSize.CSRPortPCActualSize.actual v w u Live Status.
 rewrite E. split;first by move=> H _. by move=> H;apply H.
Qed.
Lemma result {choices phase previous sample states} (v:edge_view choices phase previous sample states):
 let s:=lane_store v in four s=true ->
 CSRPortPCRedirect.CSRPortPCRedirect.execute s=
 pc (low 39 (LoFirrtl.addB_ext (put (Store.acc 8407%num s)) (delta false))).
Proof.
 move=> s A.
 rewrite (CSRPortIFUActualChoice.CSRPortIFUActualChoice.actual v) /CSRPortIFUActualChoice.CSRPortIFUActualChoice.address.
 fold s. have [Fence Sat]:=CSRPortPCPlusFour.CSRPortPCPlusFour.sources (ActualEdgeSnapshot.snap v).
 unfold four,CSRPortPCFixed.CSRPortPCFixed.four in A.
 case:(flag s 76463%num) in A |- *.
 - unfold s,lane_store. by rewrite Fence /put fit_idempotent (fit_uint_low 39).
 change (~~is_zero (Store.acc 78351%num s)=true) in A. rewrite A.
 unfold s,lane_store. by rewrite Sat /put (fit_uint_low 39).
Qed.
Theorem criterion choices inputs start xs final u w x past:
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 ordered (w::x::past) ->is_zero (Store.acc 11610%num u)=false ->fires w=true ->
 regular x u ->(CSRPortPCObserved.CSRPortPCObserved.step x u <->compatible x u).
Proof.
 move=> Init Log Prior Live Fire [Clear [Seq Path]].
 have A:=proj1 (CSRPortPCResolvedViews.CSRPortPCResolvedViews.aligned _ _ _ _ _ _ _ Log Prior).
 have [p [prev [i [uv [Tail [U _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 have [q [older [j [wv [Old [W _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Tail.
 have [r [earlier [k [xv [_ [X _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Old.
 subst u w x.
 have Align:=CSRPortPCResolvedViews.CSRPortPCResolvedViews.back xv wv uv Live.
 have Word:=path_value (ActualEdgeSnapshot.snap xv) _ _ _ _ p76112.
 have Ref:Store.acc 19147%num (lane_store uv)=pc (put (Store.acc 8407%num (lane_store xv))).
 { rewrite A /CSRPortPCResolved.CSRPortPCResolved.head Align. unfold lane_store. by rewrite Word. }
 have L:size (put (Store.acc 8407%num (lane_store xv)))= 39 by rewrite /put fit_uint_low size_low.
 have Next:CSRPortPCRedirect.CSRPortPCRedirect.execute (lane_store xv)=
  pc (low 39 (LoFirrtl.addB_ext (put (Store.acc 8407%num (lane_store xv))) (delta (amount (lane_store xv))))).
 { rewrite /amount. case Four:(four (lane_store xv));first exact (result xv Four).
   have Lin:linear (lane_store xv).
   { destruct Path as [Direct|Other]; first exact Direct.
     have Bad:=Logic.eq_trans (Logic.eq_sym Four) Other. discriminate Bad. }
   have NZ:=proj1 (CSRPortPCObserved.CSRPortPCObserved.entry xv wv uv Fire).
   rewrite (CSRPortPCReadyAdvance.CSRPortPCReadyAdvance.linear_step _ _ _ _ _ _ _ Init Old NZ Lin)
    /sequential /CSRPortPCIBFForecast.CSRPortPCIBFForecast.inc /put (fit_uint_low 39).
   by case:(small (lane_store xv)). }
 rewrite /CSRPortPCObserved.CSRPortPCObserved.step Clear Seq Next /compatible
 /CSRPortPCSequential.CSRPortPCSequential.advance Ref
 (CSRPortPCAmount.CSRPortPCAmount.exact_size _ _ _ L) (condition xv wv uv Live).
 reflexivity.
Qed.
Print Assumptions criterion.
End CSRPortPCStride.
