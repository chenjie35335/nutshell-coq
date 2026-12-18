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
From NutFixed Require Import CSRPortPCDestination CSRPortPCAddWidth CSRPortIFUTarget.
Module CSRPortPCBranch.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows
 ActualFlatEdgeView ActualRegisterLane CSRPortPCResolved.CSRPortPCResolved
 CSRPortIFUActualChoice.CSRPortIFUActualChoice CSRPortPCSumWidth.CSRPortPCSumWidth
 CSRPortPCIBFPorts.CSRPortPCIBFPorts CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance
 CSRPortPCDestination.CSRPortPCDestination.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition taken x u:=
 flag x 76463%num=false /\ is_zero (Store.acc 78351%num x)=true /\
 is_zero (Store.acc 77895%num x)=true /\ is_zero (Store.acc 78459%num x)=true /\
 flag x 76119%num=true /\ flag x 80852%num=true /\ flag x 80788%num=true /\
 is_zero (Store.acc 80819%num x)=false /\ is_zero (Store.acc 19315%num u)=true /\
 is_zero (Store.acc 19530%num u)=true /\ route u=Offset /\
 low 39 (Store.acc 52564%num u)=low 39 (Store.acc 76074%num x).
Definition target s:=value s Offset.
Theorem actual choices start xs final u w x past:
 RFObservation.logged choices start xs final (u::w::x::past) ->ordered (w::x::past) ->
 is_zero (Store.acc 11610%num u)=false ->taken x u ->
 (CSRPortPCObserved.CSRPortPCObserved.step x u <-> canonical (target u)).
Proof.
 move=> Log Prior Live [Fence [Sat [Trap [Ret [Enable [Cond [Hit [Branch [Clear [Select [Chosen Imm]]]]]]]]]]].
 have A:=proj1 (CSRPortPCResolvedViews.CSRPortPCResolvedViews.aligned _ _ _ _ _ _ _ Log Prior).
 have [p [prev [i [uv [Tail [U _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 have [q [older [j [wv [Old [W _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Tail.
 have [r [earlier [k [xv [_ [X _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Old.
 subst u w x.
 have Align:=CSRPortPCResolvedViews.CSRPortPCResolvedViews.back xv wv uv Live.
 have Word:=path_value (ActualEdgeSnapshot.snap xv) _ _ _ _ p76112.
 have Width:size (Store.acc 76112%num (lane_store xv))= 39.
 { by rewrite /lane_store Word fit_uint_low size_low. }
 have Base:low 39 (Store.acc 19147%num (lane_store uv))=low 39 (Store.acc 76112%num (lane_store xv)).
 { rewrite A /CSRPortPCResolved.CSRPortPCResolved.head Align (keep _ Width).
   by rewrite -Width low_size. }
 have Sum:=CSRPortPCAddWidth.CSRPortPCAddWidth.add _ _ _ _ Base Imm.
 have Ref:=CSRPortPCDestination.CSRPortPCDestination.actual (ActualEdgeSnapshot.snap uv).
 change (C.fit (Fuint 64) (Store.acc 19528%num (lane_store uv))=
   C.fit (Fuint 64) (value (lane_store uv) (route (lane_store uv)))) in Ref.
 rewrite Chosen /value fit_idempotent in Ref.
 rewrite /CSRPortPCObserved.CSRPortPCObserved.step Clear Select Ref
   (CSRPortIFUActualChoice.CSRPortIFUActualChoice.actual xv)
   /CSRPortIFUActualChoice.CSRPortIFUActualChoice.address Fence Sat Trap Ret
   /alu Enable Cond Hit (CSRPortIFUTarget.CSRPortIFUTarget.target xv) Branch.
 change (target (lane_store uv)=pc (put (low 39 (LoFirrtl.addB_ext
  (Store.acc 76112%num (lane_store xv)) (Store.acc 76074%num (lane_store xv))))) <-> canonical (target (lane_store uv))).
 by rewrite /put fit_uint_low (low_low _ (leqnn 39)) -Sum.
Qed.
Print Assumptions actual.
End CSRPortPCBranch.
