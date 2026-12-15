From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require X0TypeEnvironment X0ConnectionEquations ReferenceImmediateMuxSemantics ReferenceRFActiveEffectBindings ScoreboardIssueEvent DUTIssueCaptureProgress ScoreboardAdmissionBindings DUTQueueIssueNonempty DUTQueueControlWires DUTQueuePointerCanonicalStep DUTQueueHeadActual.
Module DUTQueueIssueDequeue.






Definition wires:seq(VarOrder.T*fgtyp):=[::(8176%num,Fuint 1);(8175%num,Fuint 1)].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_16578;lo_module_0_stmt_16579;lo_module_0_stmt_56317;lo_module_0_stmt_56318].
Lemma initial_types:all X0TypeEnvironment.X0TypeEnvironment.wire_initial_check wires=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames:all(fun kv=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1)lo_module_0_stmts)wires=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filters:all(fun st=>match st with Sfcnct id _=> ~~(id \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)|_=>false end)statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids.
Lemma pending st:List.In st statements ->List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - cbn[statements List.In]in Member. destruct Member as[<-|[<-|[<-|[<-|Impossible]]]].
   + exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member(129,66)Logic.eq_refl).
   + exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member(129,67)Logic.eq_refl).
   + exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member(439,125)Logic.eq_refl).
   + exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member(439,126)Logic.eq_refl).
   + contradiction Impossible.
 - have Keep:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filters Member.
   destruct st;try discriminate Keep;exact Keep.
Qed.
Local Opaque firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma wire_type id:List.In(id,Fuint 1)wires ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=>Member. have Init:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
 have Frame:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member.
 cbn[X0TypeEnvironment.X0TypeEnvironment.wire_initial_check]in Init. move/eqP:Init=>Init.
 exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view id(Fuint 1)Init Frame).
Qed.
Lemma alternate_fire:
 Store.acc 46023%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have[_ E23]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 46023%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(128,110)46023%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 8031%num)(@Eref VarOrder.T 8379%num))(erefl _)(erefl true))(erefl true).
 have[_ E39]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 46039%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(128,93)46039%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 8031%num)(@Eref VarOrder.T 8379%num))(erefl _)(erefl true))(erefl true).
 exact(Logic.eq_trans(Logic.eq_trans E23(Logic.eq_sym E39))(ScoreboardIssueEvent.ScoreboardIssueEvent.issue_fire_equals_capture view)).
Qed.
Lemma actual_readies
 (facts:DUTQueuePointerFacts.DUTQueuePointerFacts.pointer_facts(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)):
 exists q fire,
 Store.acc 1296%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::q] /\Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::fire] /\
 Store.acc 1885%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[:: ~~q||fire] /\
 Store.acc 1884%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\(q=false ->fire=false).
Proof.
 have[QueueValid _]:=DUTQueueOutputValidCanonical.DUTQueueOutputValidCanonical.actual_valids choices phase previous inputs states view facts.
 set q:=to_nat(Store.acc 314%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))!=to_nat(Store.acc 312%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 change(Store.acc 1296%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::q])in QueueValid.
 have[valid[ready[_[Fire _]]]]:=ScoreboardIssueEvent.ScoreboardIssueEvent.event_bits view.
 set fire:=valid&&ready.
 change(Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::fire])in Fire.
 have T8143:=ScoreboardAdmissionBindings.ScoreboardAdmissionBindings.wire_type view 8143%num ltac:(cbn[ScoreboardAdmissionBindings.ScoreboardAdmissionBindings.wire_fields List.In];tauto).
 have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8143%num 1296%num 1 ltac:(apply DUTQueueIssueNonempty.DUTQueueIssueNonempty.statement_pending;cbn[DUTQueueIssueNonempty.DUTQueueIssueNonempty.statements List.In];tauto)T8143.
 have ValidAlias:Store.acc 8143%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::q].
 { rewrite Alias QueueValid. by destruct q. }
 have[T24 E24]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 46024%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(128,109)46024%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 8143%num)(@Econst VarOrder.T(Fuint 1)[::false]))(erefl _)(erefl true))(erefl true).
 change(TE.vtyp 46024%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T24.
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E24. cbn[LoFirrtl.type_of_fexpr]in E24. rewrite T8143 ValidAlias in E24.
 have NotValid:Store.acc 46024%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[:: ~~q].
 { destruct q;exact E24. }
 have TAlias:=ScoreboardIssueEventBindings.ScoreboardIssueEventBindings.ready_alias_type view.
 have TValid:=DUTIssueCaptureProgress.ICP.wire_type choices phase previous inputs states view 8379%num ltac:(cbn[DUTIssueCaptureProgress.ICP.wires List.In];tauto).
 have T23:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(128,110)46023%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 8031%num)(@Eref VarOrder.T 8379%num))(erefl _)(erefl true)).
 cbn[LoFirrtl.type_of_fexpr]in T23. rewrite TAlias TValid maxnn in T23.
 have[_ E9]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 46009%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(128,111)46009%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 46024%num)(@Eref VarOrder.T 46023%num))(erefl _)(erefl true))(erefl true).
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E9. cbn[LoFirrtl.type_of_fexpr]in E9.
 rewrite T24 T23 NotValid alternate_fire Fire in E9.
 have ReadyValue:Store.acc 46009%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[:: ~~q||fire].
 { destruct q,valid,ready;exact E9. }
 have R0:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8176%num 46009%num 1 ltac:(apply pending;cbn[statements List.In];tauto)ltac:(apply wire_type;cbn[wires List.In];tauto).
 have R1:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1885%num 8176%num 1 ltac:(apply pending;cbn[statements List.In];tauto)ltac:(apply DUTQueueControlWires.DUTQueueControlWires.field_type;cbn[DUTQueueControlWires.DUTQueueControlWires.typed_fields map List.In];tauto).
 have[word[Value Sink]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8175%num(@Econst VarOrder.T(Fuint 1)[::false])ltac:(apply pending;cbn[statements List.In];tauto).
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(@Econst VarOrder.T(Fuint 1)[::false])choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 8175%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true))in Value.
 change(Some[::false]=Some word)in Value. have Same:=Some_inj Value. rewrite -Same(wire_type 8175%num ltac:(cbn[wires List.In];tauto))in Sink.
 have R2:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1884%num 8175%num 1 ltac:(apply pending;cbn[statements List.In];tauto)ltac:(apply DUTQueueControlWires.DUTQueueControlWires.field_type;cbn[DUTQueueControlWires.DUTQueueControlWires.typed_fields map List.In];tauto).
 exists q,fire. split;first exact QueueValid. split;first exact Fire.
 split;first by rewrite R1 R0 ReadyValue;destruct q,valid,ready.
 split;first by rewrite R2 Sink.
 move=>Empty. have Zero:is_zero(Store.acc 1296%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite QueueValid Empty.
 have Off:=DUTQueueIssueNonempty.DUTQueueIssueNonempty.empty_disables_issue view Zero.
 rewrite Fire in Off. destruct valid,ready;try reflexivity;discriminate Off.
Qed.
Theorem control_dequeue
 (facts:DUTQueuePointerFacts.DUTQueuePointerFacts.pointer_facts(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))r0 r1 flush:
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)
 (DUTQueueDequeueControl.DUTQueueDequeueControl.frontier
 (to_nat(Store.acc 314%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(to_nat(Store.acc 312%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))r0 r1 flush) ->
 QueueRingActualControlAlgebra.QueueRingActualControlAlgebra.dequeue
 (to_nat(Store.acc 314%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(to_nat(Store.acc 312%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))r0 r1=
 if is_zero(Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then 0 else 1.
Proof.
 move=>Controls. have[q[fire[Valid[Fire[Ready0[Ready1 Zero]]]]]]:=actual_readies facts.
 have R0:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 1885%num(Fuint 1)[::r0]Controls ltac:(cbn[DUTQueueDequeueControl.DUTQueueDequeueControl.frontier List.In];tauto).
 have R1:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 1884%num(Fuint 1)[::r1]Controls ltac:(cbn[DUTQueueDequeueControl.DUTQueueDequeueControl.frontier List.In];tauto).
 have QV:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 1296%num(Fuint 1)[::to_nat(Store.acc 314%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))!=to_nat(Store.acc 312%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))]Controls ltac:(cbn[DUTQueueDequeueControl.DUTQueueDequeueControl.frontier List.In];tauto).
 rewrite(proj2 R0)in Ready0. rewrite(proj2 R1)in Ready1. rewrite(proj2 QV)in Valid.
 have RR0:r0= ~~q||fire by injection Ready0.
 have RR1:r1=false by injection Ready1.
 have QQ:(to_nat(Store.acc 314%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))!=to_nat(Store.acc 312%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=q by injection Valid.
 rewrite /QueueRingActualControlAlgebra.QueueRingActualControlAlgebra.dequeue RR0 RR1 QQ Fire.
 destruct q,fire;cbn;try reflexivity. discriminate(Zero Logic.eq_refl).
Qed.
End Actual.
Print Assumptions control_dequeue.
End DUTQueueIssueDequeue.
