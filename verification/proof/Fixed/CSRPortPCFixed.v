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
From NutFixed Require Import CSRPortPCSequential CSRPortPCPlusFour.
Module CSRPortPCFixed.
Import CSRPortPCSequential.CSRPortPCSequential.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows
 ActualFlatEdgeView ActualRegisterLane CSRPortPCResolved.CSRPortPCResolved
 CSRPortIFUActualChoice.CSRPortIFUActualChoice CSRPortPCSumWidth.CSRPortPCSumWidth
 CSRPortPCIBFPorts.CSRPortPCIBFPorts CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition four x:=
 flag x 76463%num || ~~is_zero (Store.acc 78351%num x).
Theorem target {choices phase previous sample states} (v:edge_view choices phase previous sample states):
 let s:=lane_store v in four s ->small s=false ->
 CSRPortPCRedirect.CSRPortPCRedirect.execute s=pc (sequential s).
Proof.
 move=> s A Long.
 rewrite (CSRPortIFUActualChoice.CSRPortIFUActualChoice.actual v) /CSRPortIFUActualChoice.CSRPortIFUActualChoice.address.
 fold s. have [Fence Sat]:=CSRPortPCPlusFour.CSRPortPCPlusFour.sources (ActualEdgeSnapshot.snap v).
 change (Store.acc 76528%num s=put (CSRPortPCIBFForecast.CSRPortPCIBFForecast.inc (put (Store.acc 8407%num s)) 4)) in Fence.
 change (Store.acc 76034%num s=put (Store.acc 8407%num s)) in Sat.
 rewrite /sequential Long. unfold four in A.
 case:(flag s 76463%num) in A |- *.
 - by rewrite Fence /put fit_idempotent.
 change (~~is_zero (Store.acc 78351%num s)=true) in A. by rewrite A Sat.
Qed.
Theorem actual choices init start xs final u w x past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (u::w::x::past) ->ordered (w::x::past) ->
 is_zero (Store.acc 11610%num u)=false ->is_zero (Store.acc 75730%num u)=false ->
 is_zero (Store.acc 19315%num u)=true ->is_zero (Store.acc 19530%num u)=false ->
 small x=false ->four x ->
 (CSRPortPCObserved.CSRPortPCObserved.step x u <-> canonical (CSRPortPCSequential.CSRPortPCSequential.advance u)).
Proof.
 move=> Init Log Prior Live Normal Clean Seq NZ Lin.
 have A:=proj1 (CSRPortPCResolvedViews.CSRPortPCResolvedViews.aligned _ _ _ _ _ _ _ Log Prior).
 have [p [prev [i [uv [Tail [U _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 have [q [older [j [wv [Old [W _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Tail.
 
 have [r [earlier [k [xv [_ [X _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Old.
 subst u w x. have Target:=target xv Lin NZ.
 have Align:=CSRPortPCResolvedViews.CSRPortPCResolvedViews.back xv wv uv Live.
 have Size:=CSRPortPCActualSize.CSRPortPCActualSize.actual xv wv uv Live Normal.
 have Word:=path_value (ActualEdgeSnapshot.snap xv) _ _ _ _ p76112.
 have Ref:Store.acc 19147%num (lane_store uv)=pc (put (Store.acc 8407%num (lane_store xv))).
 { rewrite A /CSRPortPCResolved.CSRPortPCResolved.head Align. unfold lane_store. by rewrite Word. }
 have L:size (put (Store.acc 8407%num (lane_store xv)))= 39 by rewrite /put fit_uint_low size_low.
 have R0:size (sequential (lane_store xv))= 39 by rewrite /sequential /put fit_uint_low size_low.
 have Eq:low 39 (CSRPortPCSequential.CSRPortPCSequential.advance (lane_store uv))=sequential (lane_store xv).
 { rewrite /CSRPortPCSequential.CSRPortPCSequential.advance Ref (increment _ _ _ L Size) /sequential /CSRPortPCIBFForecast.CSRPortPCIBFForecast.inc.
   unfold put. rewrite [C.fit (Fuint 39) (L.addB_ext _ _)]fit_uint_low.
   by case:(small (lane_store xv)). }
 rewrite /CSRPortPCObserved.CSRPortPCObserved.step Clean Seq Target.
 change (CSRPortPCSequential.CSRPortPCSequential.advance (lane_store uv)=pc (sequential (lane_store xv)) <-> canonical (CSRPortPCSequential.CSRPortPCSequential.advance (lane_store uv))).
 rewrite (same _ _ R0). split;first exact (@proj1 _ _). by move=> H;split.
Qed.
Print Assumptions actual.
End CSRPortPCFixed.
