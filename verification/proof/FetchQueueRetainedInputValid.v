From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require FetchQueueOriginRead FetchQueueOriginStep FetchQueueFIFOOrder.
Module FetchQueueRetainedInputValid.










Lemma retained_not_empty head tail maybe valid:
 head<4 ->tail<4 ->NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty head tail maybe=false ->
 NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next false false head(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid))
 (NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next false false tail false)(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.full_next false false maybe(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)false)=false.
Proof.
 move=>Head Tail Nonempty.
 destruct head as[|[|[|[|head]]]];try discriminate Head;
 destruct tail as[|[|[|[|tail]]]];try discriminate Tail;
 destruct maybe,valid;try discriminate Nonempty;reflexivity.
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_two_views choices p0 p1 older i0 s0 i1 s1
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)Predicate source:
 FetchQueueOriginState.FetchQueueOriginState.good Predicate older source ->
 is_zero(Store.acc 46570%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 46318%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 46399%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 46316%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 46570%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true].
Proof.
 move=>[root[head[tail[maybe[Root[Head[Tail[Rep[Payload Occupied]]]]]]]]]Active NoReady Clear NoFlush.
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
 have[_ Output]:=(proj1(List.Forall_forall _ _)Frontier)(46569%num,(Fuint 1,[::~~NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty head tail maybe]))ltac:(cbn[FetchQueueControl.FetchQueueControl.frontier List.In];tauto).
 have Valid:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46570%num 46569%num 1 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have NotEmpty:NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty head tail maybe=false.
 { rewrite Valid Output in Active. destruct(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty head tail maybe);[discriminate Active|reflexivity]. }

 have HeadAfter:Store.acc 47263%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next false false head(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)).
 { rewrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after 47263%num 2 46400%num NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_prefix NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view)NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_split NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_after NutProof.FetchQueueInitialization.FetchQueueInitialization.head_pending_frame). exact NextHead. }
 have TailAfter:Store.acc 47261%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next false false tail false).
 { rewrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after 47261%num 2 46400%num NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_prefix NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view)NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_split NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_after NutProof.FetchQueueInitialization.FetchQueueInitialization.tail_pending_frame). exact NextTail. }
 have FullAfter:Store.acc 47259%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=[::NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.full_next false false maybe(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)false].
 { rewrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after 47259%num 1 46400%num NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_prefix NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view)NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_split NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_after NutProof.FetchQueueInitialization.FetchQueueInitialization.full_pending_frame). exact NextFull. }
 have HeadBound:=FetchQueueOriginState.FetchQueueOriginState.pointer_bound false false head(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)Head.
 have TailBound:=FetchQueueOriginState.FetchQueueOriginState.pointer_bound false false tail false Tail.
 have[v1[r1[f1[z1[AfterFront ResetAfter]]]]]:=FetchQueueControlView.FetchQueueControlView.actual_frontier after _ _ _ HeadBound TailBound HeadAfter TailAfter FullAfter.
 have[_ OutputAfter]:=(proj1(List.Forall_forall _ _)AfterFront)(46569%num,(Fuint 1,[::~~NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next false false head(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid))(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next false false tail false)(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.full_next false false maybe(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)false)]))ltac:(cbn[FetchQueueControl.FetchQueueControl.frontier List.In];tauto).
 have AfterValid:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection after 46570%num 46569%num 1 ltac:(apply(DUTIBFControlFields.DUTIBFControlFields.connection_pending 15596 46570%num 46569%num);cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 rewrite AfterValid OutputAfter(retained_not_empty head tail maybe valid Head Tail NotEmpty). reflexivity.
Qed.
Print Assumptions actual_two_views.
End FetchQueueRetainedInputValid.
