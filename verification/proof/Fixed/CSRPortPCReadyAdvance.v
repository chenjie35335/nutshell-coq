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
From NutFixed Require Import CSRPortPCPulse CSRPortPCSequential CSRPortPCReadyLink RFPortProduct CSRPortIFUBranchDecision.
Module CSRPortPCReadyAdvance.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows
 ActualFlatEdgeView ActualRegisterLane CSRPortPCResolved.CSRPortPCResolved
 CSRPortIFUActualChoice.CSRPortIFUActualChoice CSRPortPCSumWidth.CSRPortPCSumWidth
 CSRPortPCIBFPorts.CSRPortPCIBFPorts CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Import CSRPortPCSequential.CSRPortPCSequential RFObservation.
Theorem run choices init start xs final x past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (x::past) ->
 is_zero (Store.acc 7680%num x)=false ->
 CSRPortPCRedirect.CSRPortPCRedirect.execute x=CSRPortPCResolved.CSRPortPCResolved.pc (CSRPortPCBrIdxActual.CSRPortPCBrIdxActual.resolved x).
Proof.
 move=> Init Log NZ.
 have Advance:=CSRPortPCReadyLink.CSRPortPCReadyLink.predicted _ _ _ _ _ _ _ Init Log NZ.
 have [prefix [prev [i [w [Tail [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst x.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap w.
 have [_ [A _]]:=RFJointBits.raw Snap 80999%num 76079%num 0 0 CSRPortIFUBranchDecision.CSRPortIFUBranchDecision.m80999.
 have Mark:flag (lane_store w) 80999%num=lsb (Store.acc 76079%num (lane_store w)) by rewrite /flag /lane_store A CSRPortPCBrIdxActual.CSRPortPCBrIdxActual.bit.
 have Next:(if flag (lane_store w) 80999%num then CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.sequential (lane_store w)
    else Store.acc 8406%num (lane_store w))=CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.sequential (lane_store w).
 { rewrite Mark. case E:(lsb _);first reflexivity. exact (Advance E). }
 by rewrite (CSRPortIFUActualChoice.CSRPortIFUActualChoice.actual w) /address /alu Next.
Qed.
Lemma linear_step choices init start xs final x past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (x::past) ->
 is_zero (Store.acc 7680%num x)=false ->linear x ->
 CSRPortPCRedirect.CSRPortPCRedirect.execute x=pc (sequential x).
Proof.
 move=> Init Log NZ [A [B [D [E Path]]]].
 rewrite (run _ _ _ _ _ _ _ Init Log NZ)
  /CSRPortPCBrIdxActual.CSRPortPCBrIdxActual.resolved A B D E.
 case:(flag x 76119%num && flag x 80852%num) in Path |- *.
 - by rewrite Path.
 by rewrite (CSRPortPCReadyLink.CSRPortPCReadyLink.predicted _ _ _ _ _ _ _ Init Log NZ Path).
Qed.
Theorem actual choices init start xs final u w x past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (u::w::x::past) ->ordered (w::x::past) ->
 is_zero (Store.acc 11610%num u)=false ->is_zero (Store.acc 75730%num u)=false ->
 is_zero (Store.acc 19315%num u)=true ->is_zero (Store.acc 19530%num u)=false ->
 CSRPortPCPulse.CSRPortPCPulse.fires w=true ->linear x ->
 (CSRPortPCObserved.CSRPortPCObserved.step x u <-> canonical (advance u)).
Proof.
 move=> Init Log Prior Live Normal Clean Seq Fire Lin.
 have A:=proj1 (CSRPortPCResolvedViews.CSRPortPCResolvedViews.aligned _ _ _ _ _ _ _ Log Prior).
 have [p [prev [i [uv [Tail [U _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 have [q [older [j [wv [Old [W _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Tail.

 have [r [earlier [k [xv [_ [X _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Old.
 subst u w x.
 have NZ:=proj1 (CSRPortPCObserved.CSRPortPCObserved.entry xv wv uv Fire).
 have Target:=linear_step _ _ _ _ _ _ _ Init Old NZ Lin.
 have Align:=CSRPortPCResolvedViews.CSRPortPCResolvedViews.back xv wv uv Live.
 have Size:=CSRPortPCActualSize.CSRPortPCActualSize.actual xv wv uv Live Normal.
 have Word:=path_value (ActualEdgeSnapshot.snap xv) _ _ _ _ p76112.
 have Ref:Store.acc 19147%num (lane_store uv)=pc (put (Store.acc 8407%num (lane_store xv))).
 { rewrite A /CSRPortPCResolved.CSRPortPCResolved.head Align. unfold lane_store. by rewrite Word. }
 have L:size (put (Store.acc 8407%num (lane_store xv)))= 39 by rewrite /put fit_uint_low size_low.
 have R0:size (sequential (lane_store xv))= 39 by rewrite /sequential /put fit_uint_low size_low.
 have Eq:low 39 (advance (lane_store uv))=sequential (lane_store xv).
 { rewrite /advance Ref (increment _ _ _ L Size) /sequential /CSRPortPCIBFForecast.CSRPortPCIBFForecast.inc.
   unfold put. rewrite [C.fit (Fuint 39) (L.addB_ext _ _)]fit_uint_low.
   by case:(small (lane_store xv)). }
 rewrite /CSRPortPCObserved.CSRPortPCObserved.step Clean Seq Target.
 change (advance (lane_store uv)=pc (sequential (lane_store xv)) <-> canonical (advance (lane_store uv))).
 rewrite (same _ _ R0). split;first exact (@proj1 _ _). by move=> H;split.
Qed.
Print Assumptions actual.
End CSRPortPCReadyAdvance.
