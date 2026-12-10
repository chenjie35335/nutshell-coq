From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTLSUInnerStateTransition DUTLSUInnerStateCases DUTLSUResponseRoute DUTLSUReverseCompletionInner DUTMemoryArbiterHandshake DUTLSExecPartialResponseBindings.
Module DUTLSUReversePartialEntry.
Lemma lsb_true_nonzero (word:bits):lsb word=true ->is_zero word=false.
Proof.
 destruct word as[|bit rest];first(discriminate).
 change(bit=true ->is_zero(bit::rest)=false).
 intros ->. reflexivity.
Qed.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem next_partial_source :
 size(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 ->
 Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 3 ->
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 /\
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 is_zero(Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 intros Width Next.
 have Transition:=DUTLSUInnerStateTransition.DUTLSUInnerStateTransition.next_state view Width.
 rewrite Next in Transition.
 case Reset:(is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) in Transition;last discriminate Transition.
 have Raw:DUTLSUInnerTransitionView.DUTLSUInnerTransitionView.value_45242(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 3 by symmetry;exact Transition.
 destruct(EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.two_bits _ Width) as [a [b Word]].
 have Mode:Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 /\
 is_zero(Store.acc 45506%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 is_zero(Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { destruct a,b.
   - rewrite(DUTLSUInnerStateCases.DUTLSUInnerStateCases.mode_3 view Word)in Raw. discriminate Raw.
   - rewrite(DUTLSUInnerStateCases.DUTLSUInnerStateCases.mode_1 view Word)in Raw.
     destruct(is_zero(Store.acc 45508%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Raw;
     destruct(is_zero(Store.acc 45510%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Raw;discriminate Raw.
   - rewrite(DUTLSUInnerStateCases.DUTLSUInnerStateCases.mode_2 view Word)in Raw.
     case Fire:(is_zero(Store.acc 45506%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Raw;first discriminate Raw.
     case Partial:(is_zero(Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Raw;first discriminate Raw.
     exact(conj Word(conj Fire Partial)).
   - rewrite(DUTLSUInnerStateCases.DUTLSUInnerStateCases.mode_0 view Word)in Raw.
     destruct(is_zero(Store.acc 45512%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Raw;
     destruct(is_zero(Store.acc 45515%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Raw;discriminate Raw. }
 destruct Mode as[StateWord [Fire Partial]].
 have T44975:TE.vtyp 44975%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSExecIncompleteBindings.DUTLSExecIncompleteBindings.wire_type;cbn[DUTLSExecIncompleteBindings.DUTLSExecIncompleteBindings.wires List.In];tauto. }
 have T44946:TE.vtyp 44946%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSExecIncompleteBindings.DUTLSExecIncompleteBindings.wire_type;cbn[DUTLSExecIncompleteBindings.DUTLSExecIncompleteBindings.wires List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45506%num
 (@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 44975%num)(@Eref VarOrder.T 44946%num))
 ltac:(apply DUTLSExecPartialResponseBindings.DUTLSExecPartialResponseBindings.member_pending;cbn[DUTLSExecPartialResponseBindings.DUTLSExecPartialResponseBindings.statements List.In];tauto).
 have [_ Equation]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 45506%num 44975%num 44946%num T44975 T44946 Node.
 have Response:lsb(Store.acc 44946%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { case Bit:(lsb(Store.acc 44946%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   rewrite Equation Bit andbF in Fire. discriminate Fire. }
 have Backend:is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { rewrite -(DUTLSUResponseRoute.DUTLSUResponseRoute.inner_valid_is_backend_valid view). exact(lsb_true_nonzero _ Response). }
 exact(conj StateWord(conj Backend(conj Partial Reset))).
Qed.
Theorem previous_partial_response p1 i1 s1
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 states i1 s1):
 size(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 ->
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 3 ->
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 /\
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 is_zero(Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 intros Width Word.
 have Carry:=DUTLSUInnerStateFrame.DUTLSUInnerStateFrame.current_carry choices phase p1 previous inputs states i1 s1 view after DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.InnerState.
 change(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))in Carry.
 rewrite Word in Carry. apply(next_partial_source Width). symmetry. exact Carry.
Qed.
Theorem state2_response_next :
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 0 \/
 Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 3.
Proof.
 intros Word Response.
 destruct(EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.partial_bit view) as [bit Partial].
 destruct bit.
 - have Inner:is_zero(Store.acc 44946%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
   { rewrite(DUTLSUResponseRoute.DUTLSUResponseRoute.inner_valid_is_backend_valid view). exact Response. }
   have Next:=DUTLSExecPartialResponse.DUTLSExecPartialResponse.partial_response_next view Word Partial Inner.
   destruct(is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next.
   + right. exact Next.
   + left. exact Next.
 - left. exact(EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.full_response_next_idle view Word Partial Response).
Qed.
Theorem state2_stays_pending_no_response p1 i1 s1
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 states i1 s1):
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 (Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 1 \/
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 2) ->
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 intros Word Pending.
 case Response:(is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 have Next:=state2_response_next Word Response.
 have Carry:=DUTLSUInnerStateFrame.DUTLSUInnerStateFrame.current_carry choices phase p1 previous inputs states i1 s1 view after DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.InnerState.
 change(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))in Carry.
 destruct Next as [Zero|Three];rewrite -Carry in Zero || rewrite -Carry in Three;
 destruct Pending as [One|Two];rewrite One in Zero || rewrite Two in Zero || rewrite One in Three || rewrite Two in Three;
 discriminate.
Qed.
End Actual.
Print Assumptions next_partial_source.
Print Assumptions previous_partial_response.
Print Assumptions state2_stays_pending_no_response.
End DUTLSUReversePartialEntry.
