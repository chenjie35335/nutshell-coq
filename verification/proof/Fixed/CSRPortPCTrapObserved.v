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
From NutFixed Require Import CSRPortIFUObservedSum CSRPortIFUActualChoice CSRPortPCTrapTarget.
Module CSRPortPCTrapObserved.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency
 CSRPortPCEntry.CSRPortPCEntry CSRPortPCFuture.CSRPortPCFuture
 CSRPortPCTrapTarget.CSRPortPCTrapTarget CSRPortIFUActualChoice.CSRPortIFUActualChoice.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma clear p:lsb p=false -> (low 2 p=zeros 2 <-> nth false p 1=false).
Proof.
 destruct p as [|b [|c t]].
 - move=> _. split;reflexivity.
 - destruct b;first discriminate. move=> _. split;reflexivity.
 destruct b;first discriminate. move=> _. rewrite !low_cons low0.
 destruct c;split=> H;try discriminate;reflexivity.
Qed.
Theorem actual choices inputs result start xs final u w x past:
 generated_lo_run choices inputs=Some result ->issued choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 fires w=true ->later choices inputs start (u::w::x::past) ->
 flag x 76463%num=false -> is_zero (Store.acc 78351%num x)=true ->
 is_zero (Store.acc 77895%num x)=false ->
 lsb (vector x)=false.
Proof.
 move=> Run Issue Init Log Live Later Fence Sat Trap.
 have Bit:=CSRPortIFUObservedSum.CSRPortIFUObservedSum.execute_low _ _ _ Run Issue _ Init _ _ _ _ _ _ Log Live Later.
 have [p [prev [i [uv [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [wv [Old _]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev2 [k [xv [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old.
 subst x.
 have A:Store.acc 78443%num (lane_store xv)=low 39 (vector (lane_store xv)):=computed (ActualEdgeSnapshot.snap xv).
 rewrite (CSRPortIFUActualChoice.CSRPortIFUActualChoice.actual xv) /address Fence Sat Trap in Bit.
 change (lsb (pc (C.fit (Fuint 39) (Store.acc 78443%num (lane_store xv))))=false) in Bit.
 rewrite CSRPortIFUQueueEven.CSRPortIFUQueueEven.pc_low A in Bit.
 move:Bit. by case:(vector (lane_store xv))=>[|b t] //;rewrite low_cons.
Qed.
Print Assumptions actual.
End CSRPortPCTrapObserved.
