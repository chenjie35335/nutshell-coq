From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require DUTIBFIdleSelection DUTIBFAlignedWords IBFExtraEffectiveOffset ReferenceImmediateMuxSemantics FetchQueueReadView FetchQueueFields DUTIBFControlFields. 
Module IMCExtraSixCompressedTagHold.
Definition frontier word other := [::(51294%num,(Fuint 2,from_nat 2 1));(51406%num,(Fuint 3,from_nat 3 6));(46568%num,(Fuint 64,word));(51530%num,(Fuint 32,other))].
Definition tail_nodes := [::lo_module_0_stmt_9732;lo_module_0_stmt_9733;lo_module_0_stmt_9734;lo_module_0_stmt_9735].
Definition nodes:=DUTIBFIdleSelection.DUTIBFIdleSelection.nodes++DUTIBFAlignedWords.DUTIBFAlignedWords.nodes++tail_nodes.
Definition calculated word:=match ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier word(zeros 32))nodes with Some(_,store)=>Store.acc 51324%num store|None=>zeros 1 end.
Lemma certificate word other:size word=64 ->
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 51324%num(Fuint 1)(calculated word)(ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier word other)nodes)=true.
Proof. move=>Width. do 64 (destruct word as[|? word];first discriminate Width). destruct word;last discriminate Width. vm_compute. destruct b47,b48;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Theorem actual_tag{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1 ->
 Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 6 ->
 Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=calculated(Store.acc 46568%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>State Offset.
 have Effective:=IBFExtraEffectiveOffset.IBFExtraEffectiveOffset.effective_six view State Offset.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier(Store.acc 46568%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 51530%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 { unfold frontier.
 constructor;first exact(conj(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)State).
 constructor;first exact(conj(DUTIBFAlignedWords.DUTIBFAlignedWords.field_type view 51406%num(Fuint 3)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto))Effective).
 constructor;first exact(conj(DUTIBFAlignedWords.DUTIBFAlignedWords.field_type view 46568%num(Fuint 64)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto))Logic.eq_refl).
 constructor;first exact(conj(DUTIBFAlignedWords.DUTIBFAlignedWords.field_type view 51530%num(Fuint 32)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto))Logic.eq_refl). constructor. }
 have Equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
 { unfold nodes. apply List.Forall_app. split;first exact(DUTIBFIdleSelection.DUTIBFIdleSelection.actual_equations view).
 apply List.Forall_app. split;first exact(DUTIBFAlignedWords.DUTIBFAlignedWords.equations view).
 unfold tail_nodes.
 constructor;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,4)51528%num _ Logic.eq_refl Logic.eq_refl).
 constructor;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,5)51300%num _ Logic.eq_refl Logic.eq_refl).
 constructor;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,6)51527%num _ Logic.eq_refl Logic.eq_refl).
 constructor;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,7)51324%num _ Logic.eq_refl Logic.eq_refl). constructor. }
 have Width:size(Store.acc 46568%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=64.
 { have Field:=FetchQueueFields.FetchQueueFields.field_type view 46568%num(Fuint 64)ltac:(cbn[FetchQueueFields.FetchQueueFields.typed_fields List.In];tauto).
   have Connect:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 46568%num(@Eref VarOrder.T 46567%num)ltac:(eapply FetchQueueFields.FetchQueueFields.connection_pending;cbn[FetchQueueFields.FetchQueueFields.connections List.In];tauto).
   destruct Connect as[word[Value Sink]]. rewrite Field in Sink. rewrite Sink ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ nodes _ _ _ choices phase[::]_ _ Front Equations(certificate _ _ Width))).
Qed.
Theorem same_packet_tag choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 2 1 ->
 Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 6 ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 1 ->
 Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 3 6 ->
 Store.acc 46568%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 46568%num(ActualRegisterLane.ActualRegisterLane.lane_store before) ->
 Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store before).
Proof. move=>S0 O0 S1 O1 Packet. by rewrite(actual_tag after S1 O1)(actual_tag before S0 O0)Packet. Qed.
End IMCExtraSixCompressedTagHold.
