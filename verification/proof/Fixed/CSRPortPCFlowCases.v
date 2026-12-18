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
From NutFixed Require Import CSRPortPCRegular CSRPortPCEpcRule CSRPortPCEpcTarget
 CSRPortPCEpcAnchor CSRPortPCTrapRule CSRPortPCTrapStored CSRPortPCTrapMatch
 CSRPortPCSumWidth CSRPortData CSRPortStored.
Module CSRPortPCFlowCases.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency
 CSRPortPCEntry.CSRPortPCEntry CSRPortPCFuture.CSRPortPCFuture CSRPortPCObserved.CSRPortPCObserved
 CSRPortPCSumWidth.CSRPortPCSumWidth.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
(* A case carries only selector, source and strictly earlier state facts.
   Its index is the remaining numerical range or reserved bit condition. *)
Inductive route (x z:Store.t) p1 s0 s1:Prop -> Prop:=
| Normal t:CSRPortPCRegular.CSRPortPCRegular.dispatch x z t ->route x z p1 s0 s1 t
| Trap:CSRPortPCTrapRule.CSRPortPCTrapRule.selected x z ->
 CSRPortPCTrapStored.CSRPortPCTrapStored.delegated x z ->
 CSRPortPCTrapMatch.CSRPortPCTrapMatch.anchor x p1 s0 s1 ->
 route x z p1 s0 s1 (CSRPortPCTrapMatch.CSRPortPCTrapMatch.limits z)
| Return super:CSRPortPCEpcRule.CSRPortPCEpcRule.returning x z super ->
 CSRPortData.CSRPortData.active x 76042%num=false ->
 CSRPortStored.CSRPortStored.prior (CSRPortPCEpcAnchor.CSRPortPCEpcAnchor.source super) p1 (Some s0) s1 ->
 route x z p1 s0 s1 (canonical (low 64 (CSRPortPCEpcTarget.CSRPortPCEpcTarget.epc x super))).
Section Edges.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation z:=(lane_store u).
Theorem exact_case inputs result start xs past test:
 generated_lo_run choices inputs=Some result ->issued choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs s2 (z::lane_store w::x::past) ->
 ordered (lane_store w::x::past) ->
 fires (lane_store w)=true ->later choices inputs start (z::lane_store w::x::past) ->
 R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 route x z p1 s0 s1 test ->(step x z <-> test).
Proof.
 move=> Run Issue Init Log Prior Fire Later WB Cases.
 destruct Cases as [t Regular|Sel Same Prev|super Ret Warm Anchor].
 - exact (CSRPortPCRegular.CSRPortPCRegular.criterion _ _ _ _ _ _ _ _ _ _ _ Run Issue Init Log Prior Fire Later Regular).
 - exact (CSRPortPCTrapMatch.CSRPortPCTrapMatch.criterion v w u _ _ _ _ _ Run Issue Init Log Fire Later WB Sel Same Prev).
 exact (CSRPortPCEpcRule.CSRPortPCEpcRule.precise v w u super WB Ret Warm Anchor).
Qed.
End Edges.
Definition checked choices inputs:=
 forall start prefix final rest past older i0 s0 i1 s1 i2
 (v:edge_view choices (F.Cycle (size prefix)) older i0 s0)
 (w:edge_view choices (F.Cycle (size (rcons prefix i0))) s0 i1 s1)
 (u:edge_view choices (F.Cycle (size (rcons (rcons prefix i0) i1))) s1 i2 final),
 let xs:=rcons (rcons (rcons prefix i0) i1) i2 in
 ProtocolRun.initial_run choices inputs start ->samples inputs=cat xs rest ->
 RFObservation.logged choices start prefix older past ->
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] older i0 false=Some s0 ->
 R.eval_module choices (F.Cycle (size (rcons prefix i0))) 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 R.eval_module choices (F.Cycle (size (rcons (rcons prefix i0) i1))) 1 [::lo_module_0] 0%num [::] s1 i2 false=Some final ->
 RFObservation.logged choices start xs final (lane_store u::lane_store w::lane_store v::past) ->
 ordered (lane_store w::lane_store v::past) ->
 fires (lane_store w)=true ->later choices inputs start (lane_store u::lane_store w::lane_store v::past) ->
 exists test, route (lane_store v) (lane_store u) (F.Cycle (size (rcons prefix i0))) s0 s1 test /\ test.
Theorem derived choices inputs result:
 generated_lo_run choices inputs=Some result ->issued choices inputs ->checked choices inputs ->
 CSRPortPCObservedFuture.CSRPortPCObservedFuture.execute choices inputs.
Proof.
 move=> Run Issue Check start xs final u w x past rest Init Split Log Prior Fire Later.
 have [p [s1 [i2 [uv [Tail [U [P WB]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 have [q [s0 [i1 [wv [Old [W [Q Mid]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Tail.
 have [r [older [i0 [xv [Pre [X [T EX]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Old.
 subst u w x xs p q.
 have [test [Case Bound]]:=Check start r final rest past older i0 s0 i1 s1 i2 xv wv uv Init Split Pre EX Mid WB Log Prior Fire Later.
 exact (proj2 (exact_case xv wv uv _ _ _ _ _ _ Run Issue Init Log Prior Fire Later WB Case) Bound).
Qed.
Print Assumptions exact_case.
Print Assumptions derived.
End CSRPortPCFlowCases.
