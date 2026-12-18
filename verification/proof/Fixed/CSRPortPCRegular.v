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
From NutFixed Require Import CSRPortPCSequential CSRPortPCStride CSRPortPCBranch CSRPortPCFixed
 CSRPortIFUBranchAdvance CSRPortPCJumpObserved CSRPortPCJumpSources CSRPortPCSumWidth.
Module CSRPortPCRegular.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency
 CSRPortPCEntry.CSRPortPCEntry CSRPortPCFuture.CSRPortPCFuture
 CSRPortPCObserved.CSRPortPCObserved CSRPortPCSumWidth.CSRPortPCSumWidth.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Inductive dispatch (x u:Store.t):Prop -> Prop:=
| Straight: CSRPortPCStride.CSRPortPCStride.regular x u ->
   dispatch x u (CSRPortPCStride.CSRPortPCStride.compatible x u)
| Conditional: CSRPortPCBranch.CSRPortPCBranch.taken x u ->
   dispatch x u (canonical (CSRPortPCBranch.CSRPortPCBranch.target u))
| Transfer: CSRPortPCJumpObserved.CSRPortPCJumpObserved.jump x u ->
   dispatch x u (canonical (CSRPortPCJumpSources.CSRPortPCJumpSources.projected u)).
Theorem active choices start xs final u w past:
 RFObservation.logged choices start xs final (u::w::past) ->
 fires w=true -> is_zero (Store.acc 11610%num u)=false.
Proof.
 move=> Log Live.
 have [p [prev [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [wv [Old [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 subst u w. exact (negbTE (Logic.eq_trans (proj1 (pulse wv uv)) Live)).
Qed.
Theorem criterion choices inputs result start xs final u w x past target:
 generated_lo_run choices inputs=Some result ->issued choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 ordered (w::x::past) -> fires w=true ->later choices inputs start (u::w::x::past) ->
 dispatch x u target ->(step x u <-> target).
Proof.
 move=> Run Issue Init Log Prior Fire Later Kind.
 have Live:=active _ _ _ _ _ _ _ Log Fire.
 destruct Kind as [Lin|Taken|Jump].
 - exact (CSRPortPCStride.CSRPortPCStride.criterion _ _ _ _ _ _ _ _ _ Init Log Prior Live Fire Lin).
 - exact (CSRPortPCBranch.CSRPortPCBranch.actual _ _ _ _ _ _ _ _ Log Prior Live Taken).
 exact (CSRPortPCJumpObserved.CSRPortPCJumpObserved.actual _ _ _ _ _ _ _ _ _ _ Run Issue Init Log Fire Later Jump).
Qed.
Print Assumptions criterion.
End CSRPortPCRegular.
