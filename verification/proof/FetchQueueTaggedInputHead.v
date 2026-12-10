From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require FetchQueueTaggedFIFO FetchQueuePNPCJointHistory FetchQueuePNPCReadView FetchQueuePNPCSelectionBindings FetchRequestQueueJointHistory FetchQueueOriginState FetchQueueControlView FetchQueueLaneContracts FetchQueueReadView FetchQueueInitialization FetchQueueRegisterBindings DUTIBFControlFields.
Module FetchQueueTaggedInputHead.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids TE.vtyp.
Lemma ordered_head head tail maybe(q:FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.queue):
 head<4 ->tail<4 ->FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty head tail maybe=false ->
 exists rest,FetchQueueTaggedFIFO.FetchQueueTaggedFIFO.ordered head tail maybe q=q tail::rest.
Proof.
 move=>HB TB Empty.
 destruct head as[|[|[|[|head]]]];try discriminate HB;
 destruct tail as[|[|[|[|tail]]]];try discriminate TB;
 destruct maybe;try discriminate Empty;eexists;reflexivity.
Qed.
Theorem actual_input_owner {choices inputs previous states} k cache relay q
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 FetchQueuePNPCJointHistory.FetchQueuePNPCJointHistory.joint choices k previous cache relay q ->
 is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists head slot maybe entry rest,head<4 /\slot<4 /\
 Store.acc 47263%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 head /\
 Store.acc 47261%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 slot /\
 Store.acc 47259%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::maybe] /\
 FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty head slot maybe=false /\
 q slot=Some entry /\FetchQueueTaggedFIFO.FetchQueueTaggedFIFO.ordered head slot maybe q=Some entry::rest /\
 FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.capture_id entry<k /\
 FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.witnessed choices entry /\
 Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 46394%num(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.capture_store entry)) /\
 Store.acc 46564%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 46392%num(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.capture_store entry)) /\
 Store.acc 46568%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 46396%num(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.capture_store entry)).
Proof.
 move=>Joint Active.
 have[Base PN]:=Joint. destruct Base as[History[Good Entries]].
 destruct Good as[root[head[tail[maybe[Root[Head[Tail[Rep[Payload Occupied]]]]]]]]].
 destruct Rep as[HeadNext[TailNext FullNext]].
 have Carry47263:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47263%num 2 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_suffix root Root FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_after FetchQueueInitialization.FetchQueueInitialization.head_pending_frame.
 have Carry47261:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47261%num 2 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_suffix root Root FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_after FetchQueueInitialization.FetchQueueInitialization.tail_pending_frame.
 have Carry47259:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47259%num 1 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_suffix root Root FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_after FetchQueueInitialization.FetchQueueInitialization.full_pending_frame.
 have HeadWord:Store.acc 47263%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 head by rewrite Carry47263.
 have TailWord:Store.acc 47261%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 tail by rewrite Carry47261.
 have FullWord:Store.acc 47259%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::maybe] by rewrite Carry47259.
 have [valid[ready[flush[reset[Frontier Reset]]]]]:=FetchQueueControlView.FetchQueueControlView.actual_frontier view head tail maybe Head Tail HeadWord TailWord FullWord.
 have [_ Output]:=(proj1(List.Forall_forall _ _)Frontier)(46569%num,(Fuint 1,[::~~FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty head tail maybe]))ltac:(cbn[FetchQueueControl.FetchQueueControl.frontier List.In];tauto).
 have Valid:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46570%num 46569%num 1 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have NotEmpty:FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty head tail maybe=false.
 { rewrite Valid Output in Active. destruct(FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty head tail maybe);[discriminate Active|reflexivity]. }
 have TailActive:=FetchQueueRingAlgebra.FetchQueueRingAlgebra.active_tail head tail maybe Head Tail NotEmpty.
 have [capture Entry]:=Occupied tail Tail TailActive.
 have [Allowed Values]:=Payload tail Tail capture Entry.
 unfold FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.erase in Entry.
 destruct(q tail)as[entry|]eqn:At;last discriminate Entry. inversion Entry;subst capture.
 have[Earlier Witness]:=Entries tail entry At.
 have[rest Order]:=ordered_head head tail maybe q Head Tail NotEmpty.
 exists head,tail,maybe,entry,rest. split;first exact Head. split;first exact Tail.
 split;first exact HeadWord. split;first exact TailWord. split;first exact FullWord. split;first exact NotEmpty.
 split;first exact At. split;first by rewrite Order At. split;first exact Earlier. split;first exact Witness.
 split.
 - rewrite(FetchQueueReadView.FetchQueueReadView.actual_read view 1 tail(erefl true)Tail TailWord)
   (FetchQueueLaneContracts.FetchQueueLaneContracts.actual_carry view 1 tail root(erefl true)Tail Root)(Values 1(erefl true))ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
 - split.
   + rewrite(FetchQueuePNPCReadView.FetchQueuePNPCReadView.actual_read view 1 tail(erefl true)Tail TailWord)
     (FetchQueuePNPCJointHistory.FetchQueuePNPCJointHistory.current_payload choices k previous inputs states cache relay q view tail entry Joint Tail At)
     ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
   + rewrite(FetchQueueReadView.FetchQueueReadView.actual_read view 0 tail(erefl true)Tail TailWord)
     (FetchQueueLaneContracts.FetchQueueLaneContracts.actual_carry view 0 tail root(erefl true)Tail Root)(Values 0(erefl true))ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Print Assumptions actual_input_owner.
End FetchQueueTaggedInputHead.
