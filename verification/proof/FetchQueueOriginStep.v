From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require FetchQueueOriginState FetchQueueControlView FetchQueueEnqueueValue FetchQueueLaneContracts FetchQueueInitialization FetchQueueFields FetchQueueRegisterBindings.
Module FetchQueueOriginStep.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids TE.vtyp.
Theorem actual_step {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) P source :
 FetchQueueOriginState.FetchQueueOriginState.good P previous source ->
 (is_zero(Store.acc 46398%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->P(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 exists head enq reset,
 head<4 /\
 Store.acc 47263%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 head /\
 Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::enq] /\
 Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::reset] /\
 (enq=true ->is_zero(Store.acc 46398%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false) /\
 FetchQueueOriginState.FetchQueueOriginState.good P states(FetchQueueOriginState.FetchQueueOriginState.update source reset head enq(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=> [root[head[tail[maybe[Root[Head[Tail[Rep[Payload Occupied]]]]]]]]]Input.
 destruct Rep as[HeadNext[TailNext FullNext]].
 have Carry47263:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47263%num 2 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_suffix root Root FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_after FetchQueueInitialization.FetchQueueInitialization.head_pending_frame.
 have Carry47261:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47261%num 2 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_suffix root Root FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_after FetchQueueInitialization.FetchQueueInitialization.tail_pending_frame.
 have Carry47259:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47259%num 1 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_suffix root Root FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_after FetchQueueInitialization.FetchQueueInitialization.full_pending_frame.
 have HeadWord:Store.acc 47263%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 head by rewrite Carry47263.
 have TailWord:Store.acc 47261%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 tail by rewrite Carry47261.
 have FullWord:Store.acc 47259%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::maybe] by rewrite Carry47259.
 have [valid[ready[flush[reset[Frontier[Reset[NextHead[NextTail NextFull]]]]]]]]:=FetchQueueControlView.FetchQueueControlView.actual_next view head tail maybe Head Tail HeadWord TailWord FullWord.
 have Enqueue:=FetchQueueEnqueueValue.FetchQueueEnqueueValue.actual_enqueue view head tail maybe valid ready flush Frontier.
 have [_ ValidWord]:=(proj1(List.Forall_forall _ _)Frontier)(46398%num,(Fuint 1,[::valid]))ltac:(cbn[FetchQueueControl.FetchQueueControl.frontier List.In];tauto).
 have Valid:FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid=true ->is_zero(Store.acc 46398%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { unfold FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue. move/andP=>[Valid _]. rewrite ValidWord Valid. reflexivity. }
 have CurrentPayload:FetchQueueOriginState.FetchQueueOriginState.payloads P(ActualRegisterLane.ActualRegisterLane.lane_store view)source.
 { intros position Position capture Entry. have [Allowed Values]:=Payload position Position capture Entry. split;first exact Allowed.
 intros field Field. rewrite(FetchQueueLaneContracts.FetchQueueLaneContracts.actual_carry view field position root Field Position Root). exact(Values field Field). }
 have Capture:FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid=true ->P(ActualRegisterLane.ActualRegisterLane.lane_store view) by intro Fire;exact(Input(Valid Fire)).
 have Writes:forall field position,field<2 ->position<4 ->
 Store.acc(FetchQueueSelectionBindings.FetchQueueSelectionBindings.source field position)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint(FetchQueueSelectionBindings.FetchQueueSelectionBindings.width field))(if reset then from_nat(FetchQueueSelectionBindings.FetchQueueSelectionBindings.width field)0 else if FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid&&(position==head)then Store.acc(FetchQueueLaneContracts.FetchQueueLaneContracts.input field)(ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc(FetchQueueSelectionBindings.FetchQueueSelectionBindings.source field position)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { intros field position Field Position. exact(FetchQueueLaneContracts.FetchQueueLaneContracts.actual_write view field position head _ reset Field Position Head HeadWord Enqueue Reset). }
 exists head,(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid),reset.
 split;first exact Head. split;first exact HeadWord. split;first exact Enqueue. split;first exact Reset. split;first exact Valid.
 exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state view),(FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush head(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)),(FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush tail(FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready)),(FetchQueueRingAlgebra.FetchQueueRingAlgebra.full_next reset flush maybe(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)(FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready)).
 split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 split;first exact(FetchQueueOriginState.FetchQueueOriginState.pointer_bound reset flush head(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)Head).
 split;first exact(FetchQueueOriginState.FetchQueueOriginState.pointer_bound reset flush tail(FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready)Tail).
 split;first exact(conj NextHead(conj NextTail NextFull)). split.
 - exact(FetchQueueOriginState.FetchQueueOriginState.update_payloads P _ _ source reset head(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)_ CurrentPayload Capture Writes).
 - exact(FetchQueueOriginState.FetchQueueOriginState.update_occupied head tail maybe valid ready reset flush source _ Head Tail Occupied).
Qed.
Print Assumptions actual_step.
End FetchQueueOriginStep.
