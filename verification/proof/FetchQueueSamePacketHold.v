From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require FetchQueueOriginRead FetchQueueOriginStep FetchQueueFIFOOrder.
Module FetchQueueSamePacketHold.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module R:=FetchQueueRingAlgebra.FetchQueueRingAlgebra.
Module B:=FetchQueueRegisterBindings.FetchQueueRegisterBindings.
Module I:=FetchQueueInitialization.FetchQueueInitialization.
Module L:=FetchQueueLaneContracts.FetchQueueLaneContracts.
Module F:=FetchQueueSelectionBindings.FetchQueueSelectionBindings.
Module Read:=FetchQueueReadView.FetchQueueReadView.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Lemma live_tail_not_overwritten head tail maybe valid:
 R.empty head tail maybe=false ->R.enqueue head tail maybe valid&&(tail==head)=false.
Proof.
 unfold R.empty,R.enqueue,R.full. case Same:(head==tail).
 - rewrite (eq_sym tail head) Same /=. destruct maybe,valid;by intros.
 - by rewrite (eq_sym tail head) Same andbF.
Qed.
Lemma stopped_tail tail:tail<4 ->R.pointer_next false false tail(R.dequeue 0 0 false false)=tail.
Proof. move=>Bound. destruct tail as[|[|[|[|tail]]]];try discriminate Bound;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Theorem actual_two_views choices p0 p1 older i0 s0 i1 s1
 (view:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1)Predicate source:
 FetchQueueOriginState.FetchQueueOriginState.good Predicate older source ->
 is_zero(Store.acc 46570%num(A.lane_store view))=false ->
 Store.acc 46318%num(A.lane_store view)=[::false] ->
 Store.acc 46399%num(A.lane_store view)=[::false] ->
 Store.acc 46316%num(A.lane_store view)=[::false] ->
 forall field,field<2 ->Store.acc(Read.port field)(A.lane_store after)=Store.acc(Read.port field)(A.lane_store view).
Proof.
 move=>[root[head[tail[maybe[Root[Head[Tail[Rep[Payload Occupied]]]]]]]]]Active NoReady Clear NoFlush field Field.
 destruct Rep as[HeadNext[TailNext FullNext]].
 have Carry47263:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47263%num 2 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_suffix root Root FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_after FetchQueueInitialization.FetchQueueInitialization.head_pending_frame.
 have Carry47261:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47261%num 2 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_suffix root Root FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_after FetchQueueInitialization.FetchQueueInitialization.tail_pending_frame.
 have Carry47259:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47259%num 1 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_suffix root Root FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_after FetchQueueInitialization.FetchQueueInitialization.full_pending_frame.
 have HeadWord:Store.acc 47263%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 head by rewrite Carry47263.
 have TailWord:Store.acc 47261%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 tail by rewrite Carry47261.
 have FullWord:Store.acc 47259%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::maybe] by rewrite Carry47259.
 have [valid[ready[flush[reset[Frontier[Reset[NextHead[NextTail NextFull]]]]]]]]:=FetchQueueControlView.FetchQueueControlView.actual_next view head tail maybe Head Tail HeadWord TailWord FullWord.
 have Enqueue:=FetchQueueEnqueueValue.FetchQueueEnqueueValue.actual_enqueue view head tail maybe valid ready flush Frontier.

 have[_ ReadyWord]:=(proj1(List.Forall_forall _ _)Frontier)(46318%num,(Fuint 1,[::ready]))ltac:(cbn[FetchQueueControl.FetchQueueControl.frontier List.In];tauto).
 have[_ FlushWord]:=(proj1(List.Forall_forall _ _)Frontier)(46316%num,(Fuint 1,[::flush]))ltac:(cbn[FetchQueueControl.FetchQueueControl.frontier List.In];tauto).
 rewrite ReadyWord in NoReady. injection NoReady as ReadyFalse. subst ready.
 rewrite Reset in Clear. injection Clear as ResetFalse. subst reset.
 rewrite FlushWord in NoFlush. injection NoFlush as FlushFalse. subst flush.
 have[_ Output]:=(proj1(List.Forall_forall _ _)Frontier)(46569%num,(Fuint 1,[::~~R.empty head tail maybe]))ltac:(cbn[FetchQueueControl.FetchQueueControl.frontier List.In];tauto).
 have Valid:=A.lane_reference_connection view 46570%num 46569%num 1 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have NotEmpty:R.empty head tail maybe=false.
 { rewrite Valid Output in Active. destruct(R.empty head tail maybe);[discriminate Active|reflexivity]. }
 have NotWrite:=live_tail_not_overwritten head tail maybe valid NotEmpty.
 have TailAfter:Store.acc 47261%num(A.lane_store after)=from_nat 2 tail.
 { rewrite(A.lane_current_carry after 47261%num 2 46400%num B.tail_decl_prefix B.tail_decl_suffix(V.view_state view)(V.view_root view)B.tail_decl_split B.tail_decl_after I.tail_pending_frame)NextTail.
   change(from_nat 2(R.pointer_next false false tail(R.dequeue 0 0 false false))=from_nat 2 tail).
   by rewrite(stopped_tail tail Tail). }
 rewrite(Read.actual_read after field tail Field Tail TailAfter)(Read.actual_read view field tail Field Tail TailWord).
 rewrite(L.actual_carry after field tail(V.view_state view)Field Tail(V.view_root view)).
 rewrite(L.actual_write view field tail head(R.enqueue head tail maybe valid)false Field Tail Head HeadWord Enqueue Reset)NotWrite /=.
 exact(P.fit_idempotent(F.width field)(Store.acc(F.source field tail)(A.lane_store view))).
Qed.
Print Assumptions actual_two_views.
End FetchQueueSamePacketHold.
