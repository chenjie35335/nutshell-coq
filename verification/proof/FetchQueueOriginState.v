From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require FetchQueueLaneContracts FetchQueueRingAlgebra FetchQueueControlView FetchQueueEnqueueValue FetchQueueInitialization FetchQueueFields.
Module FetchQueueOriginState.
Definition origins := nat->option Store.t.
Definition cleared : origins := fun _=>None.
Definition update (before:origins) reset head enq (capture:Store.t) : origins :=
 fun position=>if reset then None else if enq&&(position==head)then Some capture else before position.
Definition represented (values:Store.t) head tail maybe :=
 Store.acc 47263%num values=from_nat 2 head /\Store.acc 47261%num values=from_nat 2 tail /\Store.acc 47259%num values=[::maybe].
Definition payloads (P:Store.t->Prop)(values:Store.t)(source:origins) := forall position,position<4 ->forall capture,
 source position=Some capture ->P capture /\ forall field,field<2 ->
 Store.acc(FetchQueueSelectionBindings.FetchQueueSelectionBindings.source field position)values=
 LoCircuit.LoCircuit.fit(Fuint(FetchQueueSelectionBindings.FetchQueueSelectionBindings.width field))(Store.acc(FetchQueueLaneContracts.FetchQueueLaneContracts.input field)capture).
Definition occupied head tail maybe(source:origins) := forall position,position<4 ->FetchQueueRingAlgebra.FetchQueueRingAlgebra.active head tail maybe position=true ->exists capture,source position=Some capture.
Definition good (P:Store.t->Prop) states(source:origins) :=exists root head tail maybe,
 LoCircuit.LoCircuit.state_at [::]states=Some root /\head<4 /\tail<4 /\
 represented(LoCircuit.LoCircuit.next_registers root)head tail maybe /\payloads P(LoCircuit.LoCircuit.next_registers root)source /\occupied head tail maybe source.
Lemma pointer_bound reset flush pointer fire :pointer<4 ->FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush pointer fire<4.
Proof. intro Bound. destruct pointer as[|[|[|[|pointer]]]];try (change(pointer<0=true)in Bound;rewrite ltn0 in Bound;discriminate);destruct reset,flush,fire;reflexivity. Qed.
Lemma update_payloads P before after source reset head enq capture :
 payloads P before source ->(enq=true ->P capture) ->
 (forall field position,field<2 ->position<4 ->
 Store.acc(FetchQueueSelectionBindings.FetchQueueSelectionBindings.source field position)after=
 LoCircuit.LoCircuit.fit(Fuint(FetchQueueSelectionBindings.FetchQueueSelectionBindings.width field))(if reset then from_nat(FetchQueueSelectionBindings.FetchQueueSelectionBindings.width field)0 else if enq&&(position==head)then Store.acc(FetchQueueLaneContracts.FetchQueueLaneContracts.input field)capture else Store.acc(FetchQueueSelectionBindings.FetchQueueSelectionBindings.source field position)before)) ->
 payloads P after(update source reset head enq capture).
Proof. intros Old Capture Step position Position origin Entry. unfold update in Entry.
 destruct reset;first discriminate. case Fresh:(enq&&(position==head))in Entry.
 - inversion Entry;subst origin. split.
   + apply Capture. by move/andP:Fresh=>[Enq _].
   + intros field Field. rewrite(Step field position Field Position)Fresh. reflexivity.
 - have [Allowed Values]:=Old position Position origin Entry. split;first exact Allowed.
   intros field Field. rewrite(Step field position Field Position)Fresh(Values field Field)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Lemma update_occupied head tail maybe valid ready reset flush source capture:
 head<4 ->tail<4 ->occupied head tail maybe source ->
 occupied(FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush head(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid))
 (FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush tail(FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready))
 (FetchQueueRingAlgebra.FetchQueueRingAlgebra.full_next reset flush maybe(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)(FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready))
 (update source reset head(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)capture).
Proof. intros Head Tail Old position Position Active.
 destruct reset;first (cbn[FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next FetchQueueRingAlgebra.FetchQueueRingAlgebra.full_next FetchQueueRingAlgebra.FetchQueueRingAlgebra.active FetchQueueRingAlgebra.FetchQueueRingAlgebra.count]in Active;try rewrite ltn0 in Active;discriminate).
 have Cover:=FetchQueueRingAlgebra.FetchQueueRingAlgebra.step_cover head tail maybe valid ready false flush position Head Tail Position Active.
 unfold update. case Fresh:(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid&&(position==head)).
 - exists capture. reflexivity.
 - unfold FetchQueueRingAlgebra.FetchQueueRingAlgebra.fresh in Cover. rewrite Fresh in Cover. exact(Old position Position Cover).
Qed.
Lemma initialized P choices inputs states:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->good P states cleared.
Proof. intro Run.
 have [root[Root[_ Head]]]:=FetchQueueInitialization.FetchQueueInitialization.head_initial_zero choices inputs states Run.
 have [tailroot[TailRoot[_ Tail]]]:=FetchQueueInitialization.FetchQueueInitialization.tail_initial_zero choices inputs states Run.
 have [fullroot[FullRoot[_ Full]]]:=FetchQueueInitialization.FetchQueueInitialization.full_initial_zero choices inputs states Run.
 rewrite Root in TailRoot. inversion TailRoot;subst tailroot. rewrite Root in FullRoot. inversion FullRoot;subst fullroot.
 exists root,0,0,false. split;first exact Root. split;first reflexivity. split;first reflexivity. split.
 - unfold represented. rewrite Head Tail Full. repeat split;reflexivity.
 - split.
   + intros position Position capture Entry. discriminate Entry.
   + intros position Position Active. cbn[FetchQueueRingAlgebra.FetchQueueRingAlgebra.active FetchQueueRingAlgebra.FetchQueueRingAlgebra.count]in Active. discriminate Active.
Qed.
Print Assumptions initialized.
Print Assumptions update_payloads.
Print Assumptions update_occupied.
End FetchQueueOriginState.
