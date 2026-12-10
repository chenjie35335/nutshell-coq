From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFIdleRetainedNoForcePCStep IBFExtraEffectiveOffset IBFHalfwordPCContract IBFExtraWaitingPCSources.
Module IBFEffectiveSixPCSource.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module I:=IBFIdleRetainedNoForcePCStep.IBFIdleRetainedNoForcePCStep.
Module Fields:=FetchQueueFields.FetchQueueFields.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma idle_input_offset{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 51294%num(A.lane_store view)=from_nat 2 0 ->
 Store.acc 51406%num(A.lane_store view)=from_nat 3 6 ->
 extract 2 0(Store.acc 46566%num(A.lane_store view))=from_nat 3 6.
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
Theorem actual_pc{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)extra:
 Store.acc 51294%num(A.lane_store view)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(A.lane_store view)=from_nat 3 6 ->
 Store.acc 46488%num(A.lane_store view)=[::false] ->
 Store.acc 51299%num(A.lane_store view)=cat(from_nat 3 6)(extract 38 3(Store.acc 46566%num(A.lane_store view))).
Proof.
 move=>State Effective Mask. destruct extra.
 - have Offset:=IBFExtraEffectiveOffset.IBFExtraEffectiveOffset.raw_source view State.
   rewrite P.fit_uint_low -I.low_three in Offset.
   rewrite(IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.extra_pc view State Mask) -Offset Effective. reflexivity.
 - have Offset:=idle_input_offset view State Effective.
   have PC:=A.lane_reference_connection view 46566%num 46565%num 39
   ltac:(apply(Fields.connection_pending 15598 46566%num 46565%num);cbn[Fields.connections List.In];tauto)
   ltac:(apply Fields.field_type;cbn[Fields.typed_fields List.In];tauto).
   have Width:size(Store.acc 46566%num(A.lane_store view))=39 by rewrite PC P.fit_uint_low size_low.
   have Low:low 3(Store.acc 46566%num(A.lane_store view))=from_nat 3 6 by rewrite -I.low_three Offset.
   have High:extract 38 3(Store.acc 46566%num(A.lane_store view))=high 36(Store.acc 46566%num(A.lane_store view)).
   { change(high 36(low 39(Store.acc 46566%num(A.lane_store view)))=high 36(Store.acc 46566%num(A.lane_store view))). by rewrite -{1}Width low_size. }
   have Parts:=@cat_low_high(Store.acc 46566%num(A.lane_store view))3 36 ltac:(by rewrite Width).
   rewrite Low -High in Parts.
   rewrite(IBFHalfwordPCContract.IBFHalfwordPCContract.normal_first_pc view State Mask) -{1}Width low_size.
   exact(Logic.eq_sym Parts).
Qed.
Print Assumptions actual_pc.
End IBFEffectiveSixPCSource.
