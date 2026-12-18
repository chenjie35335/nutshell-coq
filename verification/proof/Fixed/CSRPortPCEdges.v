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
From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortObservation CSRPortPCProtocol
 CSRPortPCFIFO CSRPortPCSpan CSRPortPCEntry CSRPortPCFrame CSRPortPCClock
 CSRPortPCResolved CSRPortPCXGate CSRPortPCWGate CSRPortPCLaunch CSRPortPCPacket CSRPortPCPulse.
Module CSRPortPCEdges.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCSpan.CSRPortPCSpan CSRPortPCFrame.CSRPortPCFrame
 CSRPortPCXGate.CSRPortPCXGate.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma single b : ~~is_zero [::b]=b.
Proof. by case:b. Qed.
Theorem pair choices inputs result start xs final y x past rest :
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::x::past) ->
 gates x y past /\ bus x y past.
Proof.
 move=> Run Init Split Log.
 have [p [prev [j [w [Tail [Y [P EY]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 have [q [older [i [v [Old [X [Q EX]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Tail.
 subst x y.
 have CX:samples inputs=cat q (i::j::rest) by rewrite Split P Q -!cats1 -!catA.
 have CY:samples inputs=cat p (j::rest) by rewrite Split P -cats1 -catA.
 have R0:=CSRPortPCClock.CSRPortPCClock.reset v _ _ _ _ Run CX EX.
 have R1:=CSRPortPCClock.CSRPortPCClock.reset w _ _ _ _ Run CY EY.
 have SizeX:size (Store.acc 2%num (lane_store v))= 1 by rewrite R0.
 have SizeY:size (Store.acc 2%num (lane_store w))= 1 by rewrite R1.
 have Warm:cold (lane_store w)=false by rewrite /cold R1 Q size_rcons.
 have Bit:=CSRPortPCClock.CSRPortPCClock.width_entry _ _ _ _ _ _ Init Old _ _ _ v.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 split.
 - split;first by rewrite /occupied (entry v w Bit SizeX) single.
   split;first exact (CSRPortPCWGate.CSRPortPCWGate.writeback v w SizeX SizeY Warm).
   split;first exact (CSRPortPCLaunch.CSRPortPCLaunch.active Snap).
   split;first exact (CSRPortPCLaunch.CSRPortPCLaunch.go Snap Bit).
   split;first exact (CSRPortPCClock.CSRPortPCClock.first v _ _ _ _ _ _ Run Init Old CX EX).
   split;first exact (CSRPortPCWGate.CSRPortPCWGate.redirects Snap SizeX).
   move=> Hold. by rewrite (CSRPortPCPacket.CSRPortPCPacket.hold v w Hold).
 move=> Pop.
 have [pkt [Front [PC PN]]]:=CSRPortPCPacket.CSRPortPCPacket.packet v w _ _ _ _ Init Tail Pop.
 exists pkt. split;first exact Front.
 exact (conj (f_equal CSRPortPCResolved.CSRPortPCResolved.pc PC) (f_equal CSRPortPCResolved.CSRPortPCResolved.pc PN)).
Qed.
Print Assumptions pair.
End CSRPortPCEdges.
