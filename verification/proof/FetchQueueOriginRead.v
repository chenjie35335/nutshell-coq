From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require FetchQueueOriginState FetchQueueControlView FetchQueueLaneContracts FetchQueueReadView FetchQueueInitialization FetchQueueRegisterBindings DUTIBFControlFields.
Module FetchQueueOriginRead.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids TE.vtyp.
Theorem actual_input_origin {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) P source:
 FetchQueueOriginState.FetchQueueOriginState.good P previous source ->
 is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists slot capture,slot<4 /\source slot=Some capture /\P capture /\forall field,field<2 ->
 Store.acc(FetchQueueReadView.FetchQueueReadView.port field)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit(Fuint(FetchQueueSelectionBindings.FetchQueueSelectionBindings.width field))(Store.acc(FetchQueueLaneContracts.FetchQueueLaneContracts.input field)capture).
Proof. move=>[root[head[tail[maybe[Root[Head[Tail[Rep[Payload Occupied]]]]]]]]]Active.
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
 exists tail,capture. split;first exact Tail. split;first exact Entry. split;first exact Allowed.
 intros field Field. rewrite(FetchQueueReadView.FetchQueueReadView.actual_read view field tail Field Tail TailWord).
 rewrite(FetchQueueLaneContracts.FetchQueueLaneContracts.actual_carry view field tail root Field Tail Root)(Values field Field)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Print Assumptions actual_input_origin.
End FetchQueueOriginRead.
