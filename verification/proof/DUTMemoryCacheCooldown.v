From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryCacheSpacingBindings DUTMemoryCacheTransition BooleanNodeZero BooleanNodeInactive ParameterizedRFTransitionCone DUTLSExecMisaligned DUTMemoryCacheSpacing DUTMemoryCacheConsumeIdle DUTMemoryCacheStateFrame.
Module DUTMemoryCacheCooldown.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTMemoryCacheSpacingBindings.DUTMemoryCacheSpacingBindings.member_pending;cbn[DUTMemoryCacheSpacingBindings.DUTMemoryCacheSpacingBindings.statements List.In];tauto.
Ltac typ:=apply DUTMemoryCacheSpacingBindings.DUTMemoryCacheSpacingBindings.wire_type;cbn[DUTMemoryCacheSpacingBindings.DUTMemoryCacheSpacingBindings.wires List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma small_size word :List.In word [::from_nat 3 0;from_nat 3 1;from_nat 3 2;from_nat 3 3;from_nat 3 4] ->size word=3.
Proof. cbn. intros [<-|[<-|[<-|[<-|[<-|Impossible]]]]];try reflexivity;contradiction. Qed.
Theorem small_disables_response :List.In (Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) [::from_nat 3 0;from_nat 3 1;from_nat 3 2;from_nat 3 3;from_nat 3 4] ->
 is_zero(Store.acc 211%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> Small. have Size:=small_size _ Small.
 case Active:(is_zero(Store.acc 211%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 have Word:=DUTMemoryCacheConsumeIdle.DUTMemoryCacheConsumeIdle.response_mode5 view Size Active.
 rewrite Word in Small. cbn in Small. intuition discriminate.
Qed.
Theorem idle_step_small :Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->
 List.In (Store.acc 3436%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) [::from_nat 3 0;from_nat 3 1;from_nat 3 3].
Proof. exact(DUTMemoryCacheSpacing.DUTMemoryCacheSpacing.mode_0_next view). Qed.
Theorem early_step_small :List.In (Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) [::from_nat 3 0;from_nat 3 1;from_nat 3 3] ->
 List.In (Store.acc 3436%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) [::from_nat 3 0;from_nat 3 1;from_nat 3 2;from_nat 3 3;from_nat 3 4].
Proof.
 intros [W|[W|[W|Impossible]]];last contradiction.
 - have Next:=DUTMemoryCacheSpacing.DUTMemoryCacheSpacing.mode_0_next view (Logic.eq_sym W). cbn in Next |-*. tauto.
 - have Next:=DUTMemoryCacheSpacing.DUTMemoryCacheSpacing.mode_1_next view (Logic.eq_sym W). cbn in Next |-*. tauto.
 - have Next:=DUTMemoryCacheSpacing.DUTMemoryCacheSpacing.mode_3_next view (Logic.eq_sym W). cbn in Next |-*. tauto.
Qed.
End Actual.
Theorem consumed_cooldown choices p0 p1 p2 p3 previous i0 s0 i1 s1 i2 s2 i3 s3
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 previous i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2)
 (v3:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p3 s2 i3 s3) :
 size(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=3 ->
 Store.acc 3519%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=[::true] ->
 is_zero(Store.acc 211%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))=true /\
 is_zero(Store.acc 211%num(ActualRegisterLane.ActualRegisterLane.lane_store v2))=true /\
 is_zero(Store.acc 211%num(ActualRegisterLane.ActualRegisterLane.lane_store v3))=true.
Proof.
 move=> Size Fire.
 have Idle:=DUTMemoryCacheConsumeIdle.DUTMemoryCacheConsumeIdle.consumed_idle v0 Size Fire.
 have Carry1:=DUTMemoryCacheStateFrame.DUTMemoryCacheStateFrame.current_carry choices p0 p1 previous i0 s0 i1 s1 v0 v1 DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.CacheState.
 have Carry2:=DUTMemoryCacheStateFrame.DUTMemoryCacheStateFrame.current_carry choices p1 p2 s0 i1 s1 i2 s2 v1 v2 DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.CacheState.
 have Carry3:=DUTMemoryCacheStateFrame.DUTMemoryCacheStateFrame.current_carry choices p2 p3 s1 i2 s2 i3 s3 v2 v3 DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.CacheState.
 cbn[DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.reg]in Carry1, Carry2, Carry3.
 have Word1:Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=[::false;false;false] by rewrite Carry1 Idle.
 have Early:=idle_step_small v1 Word1.
 have Word2:List.In (Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store v2)) [::from_nat 3 0;from_nat 3 1;from_nat 3 3] by rewrite Carry2.
 have Later:=early_step_small v2 Word2.
 have Word3:List.In (Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store v3)) [::from_nat 3 0;from_nat 3 1;from_nat 3 2;from_nat 3 3;from_nat 3 4] by rewrite Carry3.
 split.
 - apply small_disables_response. rewrite Word1. cbn;auto.
 - split;last exact(small_disables_response v3 Word3).
   apply small_disables_response. cbn in Word2 |-*. tauto.
Qed.
Print Assumptions consumed_cooldown.
End DUTMemoryCacheCooldown.
