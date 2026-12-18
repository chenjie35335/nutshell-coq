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
From NutFixed Require Import CSRPortPCQueuePorts CSRPortPCFIFO.
From NutFixed Require Import IBF91Cone CSRPortPCIntake CSRPortPCIBFMode CSRPortPCIBFGoTypes
 CSRPortPCIBFPulse CSRPortPCIBFPorts CSRPortPCIBFCommands.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUBoundaryTypes CSRPortIFUCan CSRPortIFUCross
 CSRPortIFUIntake CSRPortPCIBFTypes CSRPortPCIBFGo CSRPortPCFetchFrontier.
From NutFixed Require Import CSRPortIFUPull FetchQueueRingAlgebra.
Module CSRPortIFUPop.
Import CSRRead ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIntake.CSRPortPCIntake CSRPortPCIBFMode.CSRPortPCIBFMode
 CSRPortPCIBFPulse.CSRPortPCIBFPulse ActualFlatEdgeView ActualRegisterLane CSRPortIFUPull.CSRPortIFUPull.
Module V:=ValueFlowCertificates.ValueFlowCertificates.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Section Edge.
Context {choices phase previous sample states} (view:edge_view choices phase previous sample states).
Local Notation s:=(C.current_values (view_state view)).
Local Notation te:=(view_types view).
Local Notation snap:=(ActualEdgeSnapshot.snap view).
Local Notation wt:=(CSRPortPCIBFTypes.CSRPortPCIBFTypes.widths snap).
Lemma pulse:Store.acc 86785%num s=[::fire s].
Proof.
 have [_ P]:=IBF91Cone.band_value _ _ _ _ 82683%num 81441%num 81704%num
   (wt 81441%num 1 ltac:(vm_compute;reflexivity)) (wt 81704%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ h82683)).
 have [_ Q]:=IBF91Cone.band_value _ _ _ _ 86785%num 81705%num 81441%num
   (wt 81705%num 1 ltac:(vm_compute;reflexivity)) (wt 81441%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m86785)).
 rewrite Q (path_value snap _ _ _ _ p81705) IBF91Cone.fit_one /fire /take_in P bit.
 by rewrite andbC.
Qed.
Lemma ready m:Store.acc 86762%num s=code m ->clear s=false ->
 Store.acc 86770%num s=[::~~entering s || fire s && gate m s || cross m s].
Proof.
 move=> Mode Clean.
 have I:Store.acc 81785%num s=[::entering s].
 { rewrite /entering (path_value snap _ _ _ _ CSRPortPCFetchFrontier.CSRPortPCFetchFrontier.p81785) IBF91Cone.fit_one. reflexivity. }
 have H:V.frontier_facts te s (CSRPortIFUIntake.CSRPortIFUIntake.frontier (entering s) (fire s) (gate m s) (cross m s)).
 { unfold V.frontier_facts,CSRPortIFUIntake.CSRPortIFUIntake.frontier.
   constructor;first exact (conj (wt 81785%num 1 ltac:(vm_compute;reflexivity)) I).
   constructor;first exact (conj (CSRPortIFUBoundaryTypes.CSRPortIFUBoundaryTypes.widths snap 86785%num 1 ltac:(vm_compute;reflexivity)) pulse).
   constructor;first exact (conj (CSRPortIFUBoundaryTypes.CSRPortIFUBoundaryTypes.widths snap 86784%num 1 ltac:(vm_compute;reflexivity)) (permit view m Mode Clean)).
   constructor;first exact (conj (wt 86780%num 1 ltac:(vm_compute;reflexivity)) (line view m Mode)). constructor. }
 exact (proj2 (CSRPortIFUIntake.CSRPortIFUIntake.control_value view _ _ _ _ 86770%num (Fuint 1) _ H (or_introl Logic.eq_refl))).
Qed.
Theorem pop m h t b:Store.acc 86762%num s=code m ->clear s=false ->
 CSRPortPCFetchFrontier.CSRPortPCFetchFrontier.position s h t b ->
 CSRPortPCFetchFrontier.CSRPortPCFetchFrontier.deq s=(fire s && gate m s || cross m s).
Proof.
 move=> Mode Clean Pos.
 have [E [_ [D _]]]:=CSRPortPCFetchFrontier.CSRPortPCFetchFrontier.controls view h t b Pos.
 unfold lane_store in D,E. change (entering s= ~~FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty h t b) in E.
 have Go:=CSRPortPCIBFGo.CSRPortPCIBFGo.enabled snap.
 rewrite D /FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue -E
   /CSRPortPCFetchFrontier.CSRPortPCFetchFrontier.ready
   (path_value snap _ _ _ _ CSRPortPCFetchFrontier.CSRPortPCFetchFrontier.p81533)
   (ready m Mode Clean) IBF91Cone.fit_one.
 cbn [lsb head]. case Entry:(entering s).
 - by rewrite andbT.
 have Idle:fire s=false.
 { case F0:(fire s);last reflexivity. by rewrite (proj1 (Go F0)) in Entry. }
 by rewrite /cross Entry Idle !andbF.
Qed.
End Edge.
Print Assumptions pop.
End CSRPortIFUPop.
