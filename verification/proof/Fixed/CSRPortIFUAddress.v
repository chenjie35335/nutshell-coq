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
From NutFixed Require Import CSRPortPCIBFMode CSRPortPCIBFPorts CSRPortPCIBFForecast CSRPortPCFIFO.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortPCChoice CSRPortPCIBFOffset
 CSRPortPCIBFPulse CSRPortPCIBFGo CSRPortPCIBFResult CSRPortIFUOffsets CSRPortIFUGoCases CSRPortIFUBoundaryFacts.
Module CSRPortIFUAddress.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortPCIBFPorts.CSRPortPCIBFPorts
 CSRPortPCIBFMode.CSRPortPCIBFMode CSRPortPCIBFForecast.CSRPortPCIBFForecast
 CSRPortPCIBFResult.CSRPortPCIBFResult CSRPortPCIBFPulse.CSRPortPCIBFPulse
 CSRPortPCIBFOffset.CSRPortPCIBFOffset CSRPortPCIBFGo.CSRPortPCIBFGo CSRPortPCChoice.CSRPortPCChoice
 CSRPortIFUOffsets.CSRPortIFUOffsets.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition step (p:bits) (r:bool):=if r then inc p 2 else inc p 4.
Lemma increment s:
 CSRPortIFUBoundaryFacts.CSRPortIFUBoundaryFacts.classes s ->
 Store.acc 86874%num s=C.fit (Fuint 3) (offset s) ->
 lsb (Store.acc 86875%num s)=true ->
 fit 39 (step (slice (offset s) (Store.acc 81781%num s)) (lsb (Store.acc 86792%num s))) =
 slice (advance s) (Store.acc 81781%num s).
Proof.
 move=> [a [b [c [r [u [v [j [t [O [R [_ [_ [M _]]]]]]]]]]]]] Eq More.
 rewrite M in More. rewrite Eq in O.
 rewrite R /advance /pick R. cbn [lsb head].
 have A:=CSRPortIFUOffsets.CSRPortIFUOffsets.add a b c r u v (offset s) (Store.acc 81781%num s) O More.
 by destruct r;exact A.
Qed.
Section Edge.
Context {choices phase previous sample states} (view:edge_view choices phase previous sample states).
Local Notation s:=(C.current_values (view_state view)).
Local Notation snap:=(ActualEdgeSnapshot.snap view).
Theorem finish_next m:
 Store.acc 86762%num s=code m ->here m=true ->
 finish s=true -> successor m s=Store.acc 81779%num s.
Proof.
 move=> M H. have [a [b [c [r [u [v [j [t [_ [_ [_ [X _]]]]]]]]]]]]:=CSRPortIFUBoundaryFacts.CSRPortIFUBoundaryFacts.actual view.
 unfold finish. rewrite X. move/andP=>[_ L].
 change (~~a && (if b then (if c then r else r || v) else ~~r || u)=true) in L.
 cbn [lsb head] in L. rewrite L in X.
 by move:H;destruct m;try discriminate;rewrite /successor /normal /opt X.
Qed.
Theorem more_next m:
 Store.acc 86762%num s=code m ->here m=true ->
 size (Store.acc 81781%num s)= 39 ->
 finish s=false ->more s=true ->
 put (successor m s)=slice (advance s) (Store.acc 81781%num s).
Proof.
 move=> Mode Here Size No Yes.
 have Cases:=CSRPortIFUBoundaryFacts.CSRPortIFUBoundaryFacts.actual view.
 have [_ More]:=andP Yes.
 have Hit:=proj1 (andP Yes). rewrite /finish Hit in No.
 have A:=increment s Cases (proj2 (effective snap)) More.
 have Low:=CSRPortIFUGoCases.CSRPortIFUGoCases.offset_source view m Mode.
 move:Cases=>[a [b [c [r [u [v [j [t [_ [R [_ [X _]]]]]]]]]]]].
 rewrite X in No. change (~~a && (if b then (if c then r else r || v) else ~~r || u)=false) in No. rewrite No in X.
 have Eq:record_pc m s=slice (offset s) (Store.acc 81781%num s).
 { unfold offset,pick. rewrite Low. destruct m;try discriminate.
   - exact (CSRPortIFUOffsets.CSRPortIFUOffsets.section _ Size).
   - by rewrite /record_pc /extra three. }
 rewrite -A -Eq R. destruct m;try discriminate.
 - rewrite /successor /normal /opt X R. by destruct r.
 - rewrite /successor /opt X R.
   have Le:put (extra s)=extra s.
   { unfold put,extra. rewrite three. exact (trim (Store.acc 86760%num s) (Store.acc 81781%num s)). }
   by rewrite Le;destruct r.
Qed.
End Edge.
Print Assumptions finish_next.
Print Assumptions more_next.
End CSRPortIFUAddress.
