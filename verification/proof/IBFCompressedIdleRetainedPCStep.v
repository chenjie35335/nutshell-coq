From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFCompressedRetainActualReady FetchQueueSamePacketHold IBFCompressedSamePacketPCAdvance IBFExtraWaitingPCSources IBFHalfwordPCContract FetchQueueFields DUTIBFIdleSelection DUTIBFInputTypes ReferenceImmediateMuxSemantics ImmediatePayloadNodeSemantics ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module IBFCompressedIdleRetainedPCStep.










Lemma low_three word:extract 2 0 word=low 3 word.
Proof. change(high 3(low 3 word)=low 3 word). by rewrite -{1}(size_low 3 word)high_size. Qed.
Lemma packet_parts word (upper:bool):size word= 39 ->extract 2 0 word=from_nat 3(if upper then 4 else 0) ->
 cat(from_nat 3(if upper then 4 else 0))(extract 38 3 word)=word.
Proof.
 move=>Width Low. have L:low 3 word=from_nat 3(if upper then 4 else 0) by rewrite -low_three Low.
 have H:extract 38 3 word=high 36 word.
 { change(high 36(low 39 word)=high 36 word). by rewrite -{1}Width low_size. }
 have Split:=@cat_low_high word 3 36 ltac:(by rewrite Width).
 by rewrite L -H in Split.
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma idle_input_offset{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(upper:bool):
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 ->
 Store.acc 51406%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3(if upper then 4 else 0) ->
 extract 2 0(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3(if upper then 4 else 0).
Proof.
 move=>State Offset.
 have[_ Guard]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51549%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(75,112)51549%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 51294%num)(@Econst VarOrder.T(Fuint 2)[::false;false]))(erefl _)(erefl true))(erefl true).
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard.
 rewrite(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)State in Guard.
 change(Store.acc 51549%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Guard.
 have[ExtractType Extract]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::] _ _ 51548%num 46566%num 2 0
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(75,113)51548%num(@Eprim_unop VarOrder.T(Uextr 2 0)(@Eref VarOrder.T 46566%num))(erefl _)(erefl true)).
 have Mux:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view(75,115)51406%num 51549%num 51548%num 51292%num 3(erefl _)(erefl true)ExtractType(DUTIBFInputTypes.DUTIBFInputTypes.field_type view 51292%num(Fuint 3)ltac:(cbn[DUTIBFInputTypes.DUTIBFInputTypes.typed_fields List.In];tauto))ltac:(by rewrite Guard).
 have Actual:Store.acc 51406%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 2 0(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite Mux Extract. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(size_extract 2 0 _). }
 by rewrite Actual in Offset.
Qed.
Theorem actual_two_views choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)Predicate source (upper:bool):
 NutProof.FetchQueueOriginState.FetchQueueOriginState.good Predicate older source ->
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 2 0 ->
 Store.acc 51406%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3(if upper then 4 else 0) ->
 Store.acc 51324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] ->
 nth false(Store.acc 46500%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))0=false ->
 Store.acc 46570%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] ->
 Store.acc 46399%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] ->
 Store.acc 46316%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] ->
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 1 ->
 Store.acc 51292%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 3(if upper then 6 else 2) ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false] ->
 Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=low 39(LoFirrtl.addB_ext(Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))(from_nat 2 2)).
Proof.
 move=>Good State0 Offset0 Ordinary Second Input Mask0 Reset Flush State1 Offset1 Mask1.
 have NoReady:Store.acc 46318%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false]
 by rewrite(NutProof.IBFCompressedRetainActualReady.IBFCompressedRetainActualReady.actual_ready before false upper State0 Offset0 Ordinary Second Input Mask0).
 have Active:is_zero(Store.acc 46570%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=false by rewrite Input.
 have Same:=NutProof.FetchQueueSamePacketHold.FetchQueueSamePacketHold.actual_two_views choices p0 p1 older i0 s0 i1 s1 before after Predicate source Good Active NoReady Reset Flush 1(erefl true).
 change(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))in Same.
 have PC:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection before 46566%num 46565%num 39 ltac:(apply(NutProof.FetchQueueFields.FetchQueueFields.connection_pending 15598 46566%num 46565%num);cbn[NutProof.FetchQueueFields.FetchQueueFields.connections List.In];tauto)ltac:(apply NutProof.FetchQueueFields.FetchQueueFields.field_type;cbn[NutProof.FetchQueueFields.FetchQueueFields.typed_fields List.In];tauto).
 have Width:size(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))= 39 by rewrite PC NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have InputNormal:low 39(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before).
 { by rewrite -{1}Width low_size. }
 have Parts:=packet_parts _ upper (Width)(idle_input_offset before upper State0 Offset0).
 have Advance:=NutProof.IBFCompressedSamePacketPCAdvance.IBFCompressedSamePacketPCAdvance.two_plus_four (extract 38 3(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))) upper (size_extract 38 3(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))).
 rewrite Parts in Advance.
 rewrite(IBFHalfwordPCContract.IBFHalfwordPCContract.normal_first_pc before State0 Mask0)(IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.extra_pc after State1 Mask1)Offset1 Same InputNormal.
 change(cat(from_nat 3(if upper then 6 else 2))(extract 38 3(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)))=low 39(LoFirrtl.addB_ext(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))(from_nat 2 2))).
 exact(Logic.eq_sym Advance).
Qed.
Print Assumptions actual_two_views.
End IBFCompressedIdleRetainedPCStep.
