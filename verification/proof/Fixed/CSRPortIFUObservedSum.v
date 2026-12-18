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
Module CSRPortIFUObservedSum.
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
Theorem execute_low xs final u w x past:
 RFObservation.logged choices start xs final (u::w::x::past) ->
 fires w=true -> later choices inputs start (u::w::x::past) ->
 lsb (CSRPortPCRedirect.CSRPortPCRedirect.execute x)=false.
Proof.
 move=> Log Live Later.
 have Bit:=CSRPortIFUFutureEven.CSRPortIFUFutureEven.effective _ _ _ Run Issue _ Init _ _ _ _ Live Later.
 have [p [prev [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [wv [Old [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev2 [k [xv [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old.
 subst u w x.
 by rewrite -(CSRPortPCRedirect.CSRPortPCRedirect.observed xv wv uv past Live).
Qed.
Theorem jump_low xs final u w x past:
 RFObservation.logged choices start xs final (u::w::x::past) ->
 fires w=true -> later choices inputs start (u::w::x::past) ->
 Store.acc 8367%num x=zeros 3 ->
 Store.acc 8409%num x=[::true] -> Store.acc 8351%num x=[::false] ->
 CSRPortIFUJumpTarget.CSRPortIFUJumpTarget.coded x ->
 is_zero (Store.acc 77895%num x)=true ->
 lsb (CSRPortIFUJumpTarget.CSRPortIFUJumpTarget.sum x)=false.
Proof.
 move=> Log Live Later U Ready Clean Op No.
 have Bit:=execute_low _ _ _ _ _ _ Log Live Later.
 have [p [prev [i [uv [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [wv [Old _]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev2 [k [xv [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old.
 subst x.
 rewrite (CSRPortIFUJumpTarget.CSRPortIFUJumpTarget.jump xv U Ready Clean Op) No in Bit.
 change (lsb (pc (C.fit (Fuint 39) (CSRPortIFUJumpTarget.CSRPortIFUJumpTarget.sum (lane_store xv))))=false) in Bit.
 by rewrite CSRPortIFUQueueEven.CSRPortIFUQueueEven.pc_low in Bit.
Qed.
End Run.
Print Assumptions execute_low.
Print Assumptions jump_low.
End CSRPortIFUObservedSum.
