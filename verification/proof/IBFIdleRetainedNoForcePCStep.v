From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFOffsetTwoActualReady FetchQueueSamePacketHold IBFExtraSamePacketPCAdvance IBFExtraWaitingPCSources IBFHalfwordPCContract FetchQueueFields DUTIBFIdleSelection DUTIBFInputTypes ReferenceImmediateMuxSemantics ImmediatePayloadNodeSemantics ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module IBFIdleRetainedNoForcePCStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module Fields:=FetchQueueFields.FetchQueueFields.
Module Q:=FetchQueueOriginState.FetchQueueOriginState.
Module Ready:=IBFOffsetTwoActualReady.IBFOffsetTwoActualReady.
Module Hold:=FetchQueueSamePacketHold.FetchQueueSamePacketHold.
Module Math:=IBFExtraSamePacketPCAdvance.IBFExtraSamePacketPCAdvance.
Module Extra:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.
Lemma low_three word:extract 2 0 word=low 3 word.
Proof. change(high 3(low 3 word)=low 3 word). by rewrite -{1}(size_low 3 word)high_size. Qed.
Lemma packet_parts word:size word= 39 ->extract 2 0 word=from_nat 3 2 ->
 cat(from_nat 3 2)(extract 38 3 word)=word.
Proof.
 move=>Width Low. have L:low 3 word=from_nat 3 2 by rewrite -low_three Low.
 have H:extract 38 3 word=high 36 word.
 { change(high 36(low 39 word)=high 36 word). by rewrite -{1}Width low_size. }
 have Split:=@cat_low_high word 3 36 ltac:(by rewrite Width).
 by rewrite L -H in Split.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma idle_input_offset{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 51294%num(A.lane_store view)=from_nat 2 0 ->
 Store.acc 51406%num(A.lane_store view)=from_nat 3 2 ->
 extract 2 0(Store.acc 46566%num(A.lane_store view))=from_nat 3 2.
Proof.
 move=>State Offset.
 have[_ Guard]:=P.node_legacy choices phase[::] _ _ 51549%num _
 (M.equation view(75,112)51549%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 51294%num)(@Econst VarOrder.T(Fuint 2)[::false;false]))(erefl _)(erefl true))(erefl true).
 rewrite value_binary P.value_ref P.value_literal in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard.
 rewrite(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)State in Guard.
 change(Store.acc 51549%num(A.lane_store view)=[::true])in Guard.
 have[ExtractType Extract]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::] _ _ 51548%num 46566%num 2 0
 (M.equation view(75,113)51548%num(@Eprim_unop VarOrder.T(Uextr 2 0)(@Eref VarOrder.T 46566%num))(erefl _)(erefl true)).
 have Mux:=M.active_mux view(75,115)51406%num 51549%num 51548%num 51292%num 3(erefl _)(erefl true)ExtractType(DUTIBFInputTypes.DUTIBFInputTypes.field_type view 51292%num(Fuint 3)ltac:(cbn[DUTIBFInputTypes.DUTIBFInputTypes.typed_fields List.In];tauto))ltac:(by rewrite Guard).
 have Actual:Store.acc 51406%num(A.lane_store view)=extract 2 0(Store.acc 46566%num(A.lane_store view)).
 { rewrite Mux Extract. apply P.fit_at_width. exact(size_extract 2 0 _). }
 by rewrite Actual in Offset.
Qed.
Theorem actual_two_views choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1)Predicate source:
 Q.good Predicate older source ->
 Store.acc 51294%num(A.lane_store before)=from_nat 2 0 ->
 Store.acc 51406%num(A.lane_store before)=from_nat 3 2 ->
 Store.acc 51324%num(A.lane_store before)=[::false] ->
 nth false(Store.acc 46500%num(A.lane_store before))1=false ->
 Store.acc 46570%num(A.lane_store before)=[::true] ->
 Store.acc 46488%num(A.lane_store before)=[::false] ->
 (extract 2 0(Store.acc 46564%num(A.lane_store before))==from_nat 3 4)=false ->
 Store.acc 46399%num(A.lane_store before)=[::false] ->
 Store.acc 46316%num(A.lane_store before)=[::false] ->
 Store.acc 51294%num(A.lane_store after)=from_nat 2 1 ->
 Store.acc 51292%num(A.lane_store after)=from_nat 3 6 ->
 Store.acc 46488%num(A.lane_store after)=[::false] ->
 Store.acc 51299%num(A.lane_store after)=low 39(LoFirrtl.addB_ext(Store.acc 51299%num(A.lane_store before))(from_nat 3 4)).
Proof.
 move=>Good State0 Offset0 Ordinary Second Input Mask0 NotForce Reset Flush State1 Offset1 Mask1.
 have NoReady:Store.acc 46318%num(A.lane_store before)=[::false]
 by rewrite(Ready.actual_ready before false State0 Offset0 Ordinary Second Input Mask0)NotForce andbF.
 have Active:is_zero(Store.acc 46570%num(A.lane_store before))=false by rewrite Input.
 have Same:=Hold.actual_two_views choices p0 p1 older i0 s0 i1 s1 before after Predicate source Good Active NoReady Reset Flush 1(erefl true).
 change(Store.acc 46566%num(A.lane_store after)=Store.acc 46566%num(A.lane_store before))in Same.
 have PC:=A.lane_reference_connection before 46566%num 46565%num 39 ltac:(apply(Fields.connection_pending 15598 46566%num 46565%num);cbn[Fields.connections List.In];tauto)ltac:(apply Fields.field_type;cbn[Fields.typed_fields List.In];tauto).
 have Width:size(Store.acc 46566%num(A.lane_store before))= 39 by rewrite PC P.fit_uint_low size_low.
 have InputNormal:low 39(Store.acc 46566%num(A.lane_store before))=Store.acc 46566%num(A.lane_store before).
 { by rewrite -{1}Width low_size. }
 have Parts:=packet_parts _(Width)(idle_input_offset before State0 Offset0).
 have Advance:=Math.two_plus_four (extract 38 3(Store.acc 46566%num(A.lane_store before)))(size_extract 38 3(Store.acc 46566%num(A.lane_store before))).
 rewrite Parts in Advance.
 rewrite(IBFHalfwordPCContract.IBFHalfwordPCContract.normal_first_pc before State0 Mask0)(Extra.extra_pc after State1 Mask1)Offset1 Same InputNormal.
 change(cat(from_nat 3 6)(extract 38 3(Store.acc 46566%num(A.lane_store before)))=low 39(LoFirrtl.addB_ext(Store.acc 46566%num(A.lane_store before))(from_nat 3 4))).
 exact(Logic.eq_sym Advance).
Qed.
Print Assumptions actual_two_views.
End IBFIdleRetainedNoForcePCStep.
