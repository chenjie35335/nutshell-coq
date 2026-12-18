From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution.
From NutFixed Require Import TLBExecution.
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import TLBAddressQueueMemory TLBAddressQueuePorts TLBPairedQueue TLBWalkLink
 CheckerRows RFPortObservation RFPortStorage RFPortJointWindow RFPortJointZeroPath ForwardNodes TLBAddressQueue.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import CheckerWiring.
From NutFixed Require Import MemoryPayloadBus.
From NutFixed Require Import MemoryPayloadIdle LSUResponseTransition LSUResponseStateCone
 LSUResponsePredecessor LSUResponseRegister RFPortJointBus RFPortJointTokenInput RFPortJointPageFinish RFPortJointBusyOrigin MemoryPayloadAccept.
Module MemoryPayloadPending.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane ForwardNodes.CSRRead LoRunPrefixSamples.LoRunPrefixSamples.
Local Notation advance:=LSUResponseStateCone.LSUResponseStateCone.next.
Lemma reset_wire:CheckerWiring.chain S.table S.base CheckerWiring.regs 1 80175%num 2%num [::18551;23512;94048;102334].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Lemma finished {choices phase states state te} (snap:S.snapshot choices phase states state te):
 let s:=C.current_values state in enabled s 80154%num=lsb (Store.acc 3625%num s).
Proof.
 move=> s.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (ForwardNodes.ForwardNodes.find_member _ RFJointPageFinish.m1019)) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (wire snap _ _ RFJointPageFinish.t1768) in V.
 rewrite /enabled /s (CheckerWiring.path_value snap _ _ _ _ RFJointPageFinish.p80154)
    V (CheckerWiring.path_value snap _ _ _ _ RFJointPageFinish.p1768) !fit_idempotent MemoryPayloadAccept.unit.
 by case:(lsb _).
Qed.
Definition step s (old:bool):= ~~lsb (Store.acc 2%num s) &&
 (lsb (Store.acc 3729%num s) || (old && ~~lsb (Store.acc 3625%num s))).
Fixpoint history stores:=match stores with
 |[::]=>false
 |s::past=>step s (history past) end.
Definition quiet s:=~~lsb (Store.acc 2%num s) && ~~lsb (Store.acc 3625%num s).
Definition open_request stores:=exists recent issue older,
 stores=recent++issue::older /\ all quiet recent /\
 lsb (Store.acc 2%num issue)=false /\ lsb (Store.acc 3729%num issue)=true.
Lemma opened stores:history stores=true <->open_request stores.
Proof.
 elim:stores=>[|s stores IH].
 - split;first discriminate. move=> [recent [issue [older [Eq _]]]]. by destruct recent.
 split.
 - move=> /andP[/negPf Reset /orP[Begin|/andP[Prev Still]]].
   + by exists [::],s,stores.
   have [recent [issue [older [Eq [Hold Source]]]]]:=proj1 IH Prev.
   exists (s::recent),issue,older. split;first by rewrite Eq.
   split;last exact Source. have Q:quiet s by rewrite /quiet Reset Still.
   exact (introT andP (conj Q Hold)).
 move=> [[|t recent] [issue [older [Eq [Hold [Reset Begin]]]]]].
 - injection Eq as Head Tail. subst issue older. by rewrite /= /step Reset Begin.
 injection Eq as Head Tail. subst t stores.
 have /andP[/andP[Clear No] Quiet]:=Hold.
 have Prev:history (recent++issue::older)=true.
 { apply (proj2 IH). by exists recent,issue,older. }
 by rewrite /= /step Clear Prev No orbT.
Qed.
Lemma transition finish enable valid reqready ready reqvalid pf partial a b:
 (reqvalid=true -> a=false /\ b=false) ->
 (C.fit (Fuint 2) (from_nat 2 (advance finish enable valid reqready ready reqvalid pf partial a b))==[::true;false]) =
 ([&&reqvalid,reqready & enable] || (([::a;b]==[::true;false]) && ~~finish)).
Proof.
 move=> Idle. case Valid:reqvalid.
 - have [A B]:=Idle Valid. rewrite A B. by destruct reqready,enable.
 destruct a,b;first reflexivity.
 - by destruct finish,pf.
 - by destruct ready,valid,partial.
 by destruct reqready.
Qed.
Section Trace.
Variables (choices:F.invalid_choices) (init:C.sample) (start:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start.
Lemma update xs phase previous sample states (v:edge_view choices phase previous sample states):
 ProtocolRun.execute choices start xs previous ->
 (Store.acc 80458%num (C.next_registers (view_state v))==[::true;false]) =
 step (lane_store v) (Store.acc 80458%num (lane_store v)==[::true;false]).
Proof.
 move=> Exec.
 have [finish [enable [valid [reqready [ready [reqvalid [pf [partial [a [b [Front Step]]]]]]]]]]]:=
   LSUResponseTransition.LSUResponseTransition.actual choices init start xs phase previous sample states v Init Exec.
 have Fin:Store.acc 80154%num (lane_store v)=[::finish].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold LSUResponseStateCone.LSUResponseStateCone.frontier;cbn [List.In];tauto. }
 have En:Store.acc 80157%num (lane_store v)=[::enable].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold LSUResponseStateCone.LSUResponseStateCone.frontier;cbn [List.In];tauto. }
 have Ready:Store.acc 80162%num (lane_store v)=[::reqready].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold LSUResponseStateCone.LSUResponseStateCone.frontier;cbn [List.In];tauto. }
 have Valid:Store.acc 80196%num (lane_store v)=[::reqvalid].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold LSUResponseStateCone.LSUResponseStateCone.frontier;cbn [List.In];tauto. }
 have State:Store.acc 80458%num (lane_store v)=[::a;b].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold LSUResponseStateCone.LSUResponseStateCone.frontier;cbn [List.In];tauto. }
 have Idle:reqvalid=true -> a=false /\ b=false.
 { move=> Good. rewrite Good in Valid.
   exact (MemoryPayloadIdle.request (RFStorage.snapshot v) _ _ State Valid). }
 have Snap:=RFStorage.snapshot v.
 have Accept:=RFJointTokenInput.fresh Snap _ _ _ En Ready Valid.
 have Done:enabled (lane_store v) 80154%num=lsb (Store.acc 3625%num (lane_store v))
   :=finished Snap.
 have Reset:Store.acc 80175%num (lane_store v)=[::lsb (Store.acc 2%num (lane_store v))].
 { by rewrite /lane_store (CheckerWiring.path_value Snap _ _ _ _ reset_wire) MemoryPayloadAccept.unit. }
 rewrite /step Step State Reset Accept -Done /enabled Fin.
 case:(lsb (Store.acc 2%num (lane_store v)));first reflexivity.
 rewrite (transition _ _ _ _ _ _ _ _ _ _ Idle).
 by destruct reqvalid,reqready,enable,finish.
Qed.
Theorem retained xs states stores:RFObservation.logged choices start xs states stores ->
 exists st,C.state_at [::] states=Some st /\
 (Store.acc 80458%num (C.next_registers st)==[::true;false])=history stores.
Proof.
 move=> Log. induction Log as [|p prev tail i final st Before IH Eval Root].
 - have [st [Root [_ Zero]]]:=LSUResponseRegister.LSUResponseRegister.initialized _ _ _ Init.
   exists st. split;first exact Root. by rewrite Zero.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have Eq:=Some_inj Root. subst st.
 have [old [At Prev]]:=IH.
 exists (view_state v). split;first exact (view_root v).
 by rewrite (update p _ _ _ _ v (RFJointBus.execution _ _ _ _ _ Before))
    (LSUResponseRegister.LSUResponseRegister.current_carry v old At) Prev.
Qed.
Theorem actual xs states x past:RFObservation.logged choices start xs states (x::past) ->
 (Store.acc 80458%num x==[::true;false])=history past.
Proof.
 move=> Log. have [p [st [i [v [Earlier [Eq _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [old [At Prev]]:=retained _ _ _ Earlier.
 by rewrite Eq (LSUResponseRegister.LSUResponseRegister.current_carry v old At) Prev.
Qed.
End Trace.
Print Assumptions actual.
Print Assumptions opened.
End MemoryPayloadPending.
