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
From NutFixed Require Import CSRPortPCIntakeSpan CSRPortPCResolved CSRPortPCIBFMode CSRPortPCIBFPorts CSRPortPCFIFO
 CSRPortPCIBFPhase CSRPortPCIBFPulse CSRPortPCIBFGo CSRPortPCIBFStep CSRPortPCIntake.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUOffsets CSRPortIFURequests
 CSRPortIFUCursor CSRPortPCFetchFrontier CSRPortIFUPull CSRPortPCIBFBridge.
From NutFixed Require Import CSRPortIFUAlignment CSRPortIFUGoCases CSRPortIFUAddress
 CSRPortPCIBFResult CSRPortPCIBFForecast CSRPortPCIBFOffset.
From NutFixed Require Import CSRPortIFUBoundaryFacts CSRPortPCIBFRegister IBF91Cone RFPortJointBits.
From NutFixed Require Import CSRPortIFULower CSRPortIFUPipeOrder CSRPortIFUNextRegion.
Module CSRPortIFUHalf.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import CheckerRows.CheckerRows CSRPortPCFIFO.CSRPortPCFIFO
 CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCIBFGo.CSRPortPCIBFGo
 CSRPortPCIBFMode.CSRPortPCIBFMode CSRPortIFURequests.CSRPortIFURequests
 CSRPortIFUAlignment.CSRPortIFUAlignment CSRPortIFULower.CSRPortIFULower.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Definition blocked past:=
 exists p q tail,requests past=(p,q)::tail /\ NBitsDef.extract 2 0 q<>four.
Definition proper m q past:Prop:=
 match m with
 | Extra=>lsb (address past)=false /\ (q=two \/ (q=six /\ (half (address past)->blocked past)))
 | Wait=>lsb (address past)=false
 | _=>True
 end.
Definition valid x past:=forall m,Store.acc 86762%num x=code m ->proper m (Store.acc 86760%num x) past.
Definition ready x past:=entering x=true ->address past=Store.acc 81781%num x /\ present x past.
Definition safe x past:=cold x=false /\ clear x=false /\ ready x past.
Lemma pop x past:safe x past ->deq x=true ->address (x::past)=Store.acc 81779%num x.
Proof.
 move=> [A [B _]] D. unfold deq in D. cbn [address]. by rewrite A B D.
Qed.
Lemma keep x past:safe x past ->deq x=false ->
 address (x::past)=address past /\ (blocked past ->blocked (x::past)).
Proof.
 move=> [A [B _]] D. unfold deq in D. split;first by cbn [address];rewrite A B D.
 move=> [p [q [tail [Old Out]]]]. exists p,q.
 cbn [requests]. rewrite A B /CSRPortIFUPipeOrder.CSRPortIFUPipeOrder.tick Old D.
 eexists. exact (conj Logic.eq_refl Out).
Qed.
Lemma save x past:safe x past ->deq x=false ->entering x=true ->
 NBitsDef.extract 2 0 (Store.acc 81779%num x)<>four ->blocked (x::past).
Proof.
 move=> Good No Live Out. apply (proj2 (keep x past Good No)).
 have [tail H]:=proj2 (proj2 (proj2 Good) Live).
 exists (Store.acc 81781%num x),(Store.acc 81779%num x),tail. exact (conj H Out).
Qed.
Lemma stop x past:ready x past ->proper Extra six past ->entering x=true ->
 Store.acc 81779%num x=CSRPortIFUNextRegion.CSRPortIFUNextRegion.next (Store.acc 81781%num x) ->
 ~half (Store.acc 81781%num x).
Proof.
 move=> Read [Even [E|[_ B]]] Live Next Low;first discriminate E.
 have [A [tail H]]:=Read Live. rewrite A in Even B.
 have [p [q [t [Eq No]]]]:=B Low.
 rewrite H /input in Eq. inversion Eq;subst q. apply No. rewrite Next. exact (force _ Even Low).
Qed.
Print Assumptions stop.
End CSRPortIFUHalf.
