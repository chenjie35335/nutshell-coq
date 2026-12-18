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
From NutFixed Require Import CSRPortIFUFutureEven CSRPortIFUQueueEven CSRPortIFUJumpTarget CSRPortPCIBFPorts.
From NutFixed Require Import CSRPortIFUObservedSum CSRPortPCDestination CSRPortPCJumpSources
 CSRPortPCSumWidth CSRPortPCIBFPorts.
Module CSRPortPCJumpObserved.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency
 CSRPortPCEntry.CSRPortPCEntry CSRPortPCObserved.CSRPortPCObserved CSRPortPCFuture.CSRPortPCFuture
 CSRPortPCJumpSources.CSRPortPCJumpSources CSRPortPCSumWidth.CSRPortPCSumWidth.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition jump x u:=
 Store.acc 8367%num x=zeros 3 /\ Store.acc 8409%num x=[::true] /\ Store.acc 8351%num x=[::false] /\
 CSRPortIFUJumpTarget.CSRPortIFUJumpTarget.coded x /\ is_zero (Store.acc 77895%num x)=true /\
 is_zero (Store.acc 19315%num u)=true /\ is_zero (Store.acc 19530%num u)=true /\
 CSRPortPCJumpSources.CSRPortPCJumpSources.source u (Store.acc 76117%num x) (Store.acc 76116%num x)
   (CSRPortPCDestination.CSRPortPCDestination.route u).
Theorem actual choices inputs result start xs final u w x past:
 generated_lo_run choices inputs=Some result ->issued choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 fires w=true ->later choices inputs start (u::w::x::past) ->
 jump x u ->(step x u <-> canonical (projected u)).
Proof.
 move=> Run Issue Init Log Live Later [Unit [Valid [Clean [Coded [Quiet [NE [Route Src]]]]]]].
 have Bit:=CSRPortIFUObservedSum.CSRPortIFUObservedSum.jump_low _ _ _ Run Issue _ Init
   _ _ _ _ _ _ Log Live Later Unit Valid Clean Coded Quiet.
 have [p [prev [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [wv [Old [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev2 [k [xv [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old.
 subst u w x.
 rewrite /step NE Route (CSRPortIFUJumpTarget.CSRPortIFUJumpTarget.jump xv Unit Valid Clean Coded)
    Quiet /CSRPortPCIBFPorts.CSRPortPCIBFPorts.put !(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low 39).
 exact (choice (ActualEdgeSnapshot.snap uv) _ _ Src Bit).
Qed.
Print Assumptions actual.
End CSRPortPCJumpObserved.
