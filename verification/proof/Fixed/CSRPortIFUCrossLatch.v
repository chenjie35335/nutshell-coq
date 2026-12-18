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
From NutFixed Require Import CSRPortIFUWaitRegion CSRPortIFUNextRegion.
Module CSRPortIFUCrossLatch.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortPCIBFPorts.CSRPortPCIBFPorts
 CSRPortPCIBFMode.CSRPortPCIBFMode CSRPortPCIBFForecast.CSRPortPCIBFForecast
 CSRPortPCIBFResult.CSRPortPCIBFResult CSRPortPCIBFPulse.CSRPortPCIBFPulse
 CSRPortPCIBFOffset.CSRPortPCIBFOffset CSRPortPCIBFGo.CSRPortPCIBFGo CSRPortPCChoice.CSRPortPCChoice
 CSRPortIFUOffsets.CSRPortIFUOffsets.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma offset_six s:
 CSRPortIFUBoundaryFacts.CSRPortIFUBoundaryFacts.classes s ->
 jumping s || special s=true -> Store.acc 86874%num s=[::false;true;true].
Proof.
 move=> [a [b [c [r [u [v [j [t [O [_ [_ [_ [_ [S0 J]]]]]]]]]]]]]].
 rewrite O /jumping /special S0 J. by destruct a,b,c;try discriminate.
Qed.
Section Edge.
Context {choices phase previous sample states} (view:edge_view choices phase previous sample states).
Local Notation s:=(C.current_values (view_state view)).
Local Notation snap:=(ActualEdgeSnapshot.snap view).
Theorem current m:
 Store.acc 86762%num s=code m ->here m=true ->
 size (Store.acc 81781%num s)= 39 ->
 CSRPortPCFIFO.CSRPortPCFIFO.clear s=false ->
 jumping s || special s=true ->
 Store.acc 86767%num s=[::false;true;true]++region (Store.acc 81781%num s).
Proof.
 move=> Mode Here Size Clean Cross.
 have O:=offset_six _ (CSRPortIFUBoundaryFacts.CSRPortIFUBoundaryFacts.actual view) Cross.
 rewrite (proj2 (effective snap)) in O.
 have Low:=CSRPortIFUGoCases.CSRPortIFUGoCases.offset_source view m Mode.
 have Eq:record_pc m s=slice (offset s) (Store.acc 81781%num s).
 { unfold offset,pick. rewrite Low. destruct m;try discriminate.
   - exact (CSRPortIFUOffsets.CSRPortIFUOffsets.section _ Size).
   - by rewrite /record_pc /extra three. }
 rewrite (current_pc snap m Mode Clean) Eq.
 change (fit 39 (slice (offset s) (Store.acc 81781%num s))=[::false;true;true]++region (Store.acc 81781%num s)).
 by rewrite trim /slice /fit O.
Qed.
Theorem continuation m a b:
 Store.acc 86762%num s=code m ->here m=true ->
 size (Store.acc 81781%num s)= 39 ->
 CSRPortPCFIFO.CSRPortPCFIFO.clear s=false ->
 jumping s || special s=true ->
 NBitsDef.extract 2 0 (Store.acc 81781%num s)=[::a;b;true] ->
 put (inc (put (Store.acc 86767%num s)) 4)=
 slice [::false;true;false] (CSRPortIFUNextRegion.CSRPortIFUNextRegion.next (Store.acc 81781%num s)).
Proof.
 move=> Mode Here Size Clean Cross Low.
 have Eq:=current m Mode Here Size Clean Cross.
 have PC:=CSRPortIFUOffsets.CSRPortIFUOffsets.section _ Size. rewrite Low in PC.
 change (Store.acc 81781%num s=[::a;b;true]++region (Store.acc 81781%num s)) in PC.
 have R:size (region (Store.acc 81781%num s))= 36 by rewrite /region size_extract.
 have Fit:put (Store.acc 86767%num s)=Store.acc 86767%num s.
 { rewrite Eq. exact (trim [::false;true;true] (Store.acc 81781%num s)). }
 rewrite Fit Eq /put ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 have A:=f_equal CSRPortIFUNextRegion.CSRPortIFUNextRegion.next PC.
 rewrite A. exact (Logic.eq_sym (CSRPortIFUWaitRegion.CSRPortIFUWaitRegion.crossing a b _ R)).
Qed.
End Edge.
Print Assumptions continuation.
End CSRPortIFUCrossLatch.
