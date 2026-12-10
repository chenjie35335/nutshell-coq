From Coq Require Import List ZArith PArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CSRRetainedPageFaultCancelBindings CSRRetainedPageFaultCancelControl DUTMemoryRequestPipelineTransition DUTMemoryProductiveWalkerStep DUTMemoryWalkerMissPredecessor.
Module CSRRetainedPageFaultQueryProtocol.
Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem input_flush_off:Store.acc 76%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 have[word[Value Sink]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 76%num(@Econst VarOrder.T(Fuint 1)[::false])ltac:(apply CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.pending;cbn[CSRRetainedPageFaultCancelBindings.CSRRetainedPageFaultCancelBindings.statements List.In];tauto).
 change(Some[::false]=Some word)in Value. inversion Value;subst word.
 rewrite(CSRRetainedPageFaultCancelControl.CSRRetainedPageFaultCancelControl.port_type view)in Sink. exact Sink.
Qed.
Theorem query_live_next:
 Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 3731%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 is_zero(Store.acc 107%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 3566%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true].
Proof.
 move=>Live Drop Reset.
 have Width:size(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Live.
 have Next:=DUTMemoryRequestPipelineTransition.DUTMemoryRequestPipelineTransition.query_next_state view Width.
 unfold DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3565,DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3727,DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3728,DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3566 in Next.
 rewrite Reset input_flush_off Drop Live !is_zero_singleton /= in Next.
 destruct(is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Next.
Qed.
Theorem idle_next_miss_query_active:
 size(Store.acc 4286%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->size(Store.acc 4288%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0 ->
 DUTMemoryWalkerMissPredecessor.DUTMemoryWalkerMissPredecessor.miss(Store.acc 4298%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true ->
 is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Need Out State Miss.
 case Empty:(is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have Input:Store.acc 3622%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { by rewrite(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.alias_3622 view)(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.fit_one_zero _ Empty). }
 have InputBit:DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view 3622%positive=false.
 { unfold DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values. by rewrite Input. }
 have[Raw Rest]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.actual_fields view false false false Need Out State.
 have[B0[B1[B2 Tail]]]:=DUTMemoryProductiveWalkerMath.DUTMemoryProductiveWalkerMath.empty_idle(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)InputBit.
 rewrite B0 B1 B2 in Raw.
 have Next:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4297 view).
 cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node]in Next.
 rewrite Next Raw in Miss.
 destruct(is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));discriminate Miss.
Qed.
End Actual.
Print Assumptions query_live_next.
Print Assumptions idle_next_miss_query_active.
End CSRRetainedPageFaultQueryProtocol.
