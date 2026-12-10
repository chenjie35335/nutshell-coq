From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRMscratchWriterGateBindings ActualFlatEdgeView ActualRegisterLane EffectiveWriteIntent EffectiveWriteIntentBindings ValueFlowCertificates ValueFlowTypedTargets ParameterizedRFTransitionCone.
Module CSRMscratchDUTExceptionGate.
Definition frontier (e v f:bool) := [::(41787%num,(Fuint 1,[::e]));(7967%num,(Fuint 3,from_nat 3 3));(8009%num,(Fuint 1,[::v]));(7951%num,(Fuint 1,[::f]))].
Lemma certificate e v f : ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 41784%num(Fuint 1)[::~~(e&&(v&&~~f))]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier e v f)CSRMscratchWriterGateBindings.CSRMscratchWriterGateBindings.flow_dut)=true.
Proof. destruct e,v,f;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Lemma exception_pending:List.In(@Sfcnct VarOrder.T 41787%num(@Eref VarOrder.T 42038%num))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. apply CSRMscratchWriterGateBindings.CSRMscratchWriterGateBindings.connection_pending. unfold CSRMscratchWriterGateBindings.CSRMscratchWriterGateBindings.connections;do 0 right;left;reflexivity. Qed.
Lemma live_pending:List.In(@Sfcnct VarOrder.T 8009%num(@Eref VarOrder.T 7680%num))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. apply CSRMscratchWriterGateBindings.CSRMscratchWriterGateBindings.connection_pending. unfold CSRMscratchWriterGateBindings.CSRMscratchWriterGateBindings.connections;do 1 right;left;reflexivity. Qed.
Lemma flush_pending:List.In(@Sfcnct VarOrder.T 7951%num(@Eref VarOrder.T 7950%num))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. apply CSRMscratchWriterGateBindings.CSRMscratchWriterGateBindings.connection_pending. unfold CSRMscratchWriterGateBindings.CSRMscratchWriterGateBindings.connections;do 2 right;left;reflexivity. Qed.
Theorem actual_gate_flags {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3 ->
 Store.acc 41784%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 [::~~((~~is_zero(Store.acc 41787%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) &&
 ((~~is_zero(Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))&&is_zero(Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))].
Proof.
 move=>FU.
 have TE:=EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.field_type view 41787%num(Fuint 1)ltac:(unfold EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.fields;do 6 right;left;reflexivity).
 have TV:=EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.field_type view 8009%num(Fuint 1)ltac:(unfold EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.fields;do 3 right;left;reflexivity).
 have TF:=EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.field_type view 7951%num(Fuint 1)ltac:(unfold EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.fields;left;reflexivity).
 have TU:=EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.field_type view 7967%num(Fuint 3)ltac:(unfold EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.fields;do 2 right;left;reflexivity).
 have[e E]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 41787%num 42038%num exception_pending TE.
 have[v V]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 8009%num 7680%num live_pending TV.
 have[f F]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 7951%num 7950%num flush_pending TF.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier e v f).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,frontier.
   constructor;first exact(conj TE E). constructor;first exact(conj TU FU).
   constructor;first exact(conj TV V). constructor;first exact(conj TF F). constructor. }
 have Equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))CSRMscratchWriterGateBindings.CSRMscratchWriterGateBindings.flow_dut.
 { apply List.Forall_forall. move=>st Member.
   have Tags:all(fun st=>match st with Snode _ _=>true|_=>false end)CSRMscratchWriterGateBindings.CSRMscratchWriterGateBindings.flow_dut=true by reflexivity.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Tags Member.
   have Pending:=CSRMscratchWriterGateBindings.CSRMscratchWriterGateBindings.dut_pending st Member.
   destruct st;try discriminate Tag. exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending). }
 have Gate:=proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] _ _ Front Equations(certificate e v f)).
 rewrite Gate E V F. by destruct e,v,f.
Qed.
Lemma fold_or_zero word : foldr orb false word= ~~is_zero word.
Proof. induction word as[|bit tail IH];first reflexivity. rewrite /= IH. destruct bit;reflexivity. Qed.
Theorem actual_exception_flag {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41787%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~is_zero(Store.acc 43251%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 have Eq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42038%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43251%num))
 ltac:(apply CSRMscratchWriterGateBindings.CSRMscratchWriterGateBindings.pending;unfold CSRMscratchWriterGateBindings.CSRMscratchWriterGateBindings.statements;apply List.in_or_app;right;apply List.in_or_app;right;apply List.in_or_app;right;apply List.in_or_app;right;left;reflexivity).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 42038%num _ Eq Logic.eq_refl.
 change(Store.acc 42038%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::foldr orb false(Store.acc 43251%num(ActualRegisterLane.ActualRegisterLane.lane_store view))])in Value.
 have Typ:=EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.field_type view 41787%num(Fuint 1)ltac:(unfold EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.fields;do 6 right;left;reflexivity).
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41787%num 42038%num 1 exception_pending Typ.
 rewrite Alias Value fold_or_zero.
 by destruct(is_zero(Store.acc 43251%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Qed.
Theorem actual_gate {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3 ->
 Store.acc 41784%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 [::~~((~~is_zero(Store.acc 43251%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) &&
 ((~~is_zero(Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))&&is_zero(Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))].
Proof. move=>FU. by rewrite(actual_gate_flags view FU)(actual_exception_flag view)not_is_zero_singleton. Qed.
Theorem live_unflushed_gate {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3 ->
 Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 41784%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_zero(Store.acc 43251%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof. move=>FU Live Flush. by rewrite(actual_gate view FU)Live Flush /= andbT negbK. Qed.
Print Assumptions actual_gate.
Print Assumptions live_unflushed_gate.
End CSRMscratchDUTExceptionGate.
