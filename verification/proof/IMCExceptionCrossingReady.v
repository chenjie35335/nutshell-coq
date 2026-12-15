From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require IBFOffsetTwoCanIn IBFExtraEffectiveOffset IBFQueueReadyRoute IBFFragmentControlTypes IBFIdleOddNoValid DUTIBFControlFields DUTIBFIdleSelection DUTIBFAlignedWords ReferenceImmediateMuxSemantics ParameterizedRFTransitionCone.
From NutProof Require IBFExtraSixSequentialReady.
(* The extra-only certificate used the offset register 51292.  At a saved
   crossing producer in idle, the low bits of the input PC supply the
   effective offset instead.  The shared control cone only reads 51406. *)
Module IMCExceptionCrossingReady.
Definition nodes:=take 38 IBFOffsetTwoCanIn.IBFOffsetTwoCanIn.nodes.
Definition frontier(extra b0 b1 b2:bool):=[::
 (51294%num,(Fuint 2,from_nat 2 (if extra then 1 else 0)));(51406%num,(Fuint 3,from_nat 3 6));
 (51324%num,(Fuint 1,[::false]));(46500%num,(Fuint 4,[::b0;b1;b2;true]));
 (46570%num,(Fuint 1,[::true]))].
Lemma certificate (extra:bool) b0 b1 b2:
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 51312%num(Fuint 1)[::true]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier extra b0 b1 b2)nodes)=true.
Proof. destruct extra,b0,b1,b2;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids TE.vtyp ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Theorem actual_load{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(extra:bool):
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 (if extra then 1 else 0) ->
 Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 6 ->
 Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 nth false(Store.acc 46500%num(ActualRegisterLane.ActualRegisterLane.lane_store view))3=true ->
 TE.vtyp 51312%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 51312%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>State Effective Ordinary Input Sequential.
 have Branch:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46500%num 46499%num 4
 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)
 ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have Width:size(Store.acc 46500%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 4 by rewrite Branch ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[b0[b1[b2[b3 Word]]]]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_four _ Width.
 rewrite Word /= in Sequential. subst b3.
 have[OrdinaryType _]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,7)51324%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 51527%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))Logic.eq_refl Logic.eq_refl.
 change(TE.vtyp 51324%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in OrdinaryType.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier extra b0 b1 b2).
 { unfold frontier.
   constructor;first exact(conj(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)State).
   constructor;first exact(conj(DUTIBFAlignedWords.DUTIBFAlignedWords.field_type view 51406%num(Fuint 3)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto))Effective).
   constructor;first exact(conj OrdinaryType Ordinary).
   constructor;first exact(conj(DUTIBFControlFields.DUTIBFControlFields.field_type view 46500%num(Fuint 4)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))Word).
   constructor;first exact(conj(DUTIBFControlFields.DUTIBFControlFields.field_type view 46570%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))Input).
   constructor. }
 exact(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound(frontier extra b0 b1 b2)nodes 51312%num(Fuint 1)[::true]choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)Front(IBFExtraSixSequentialReady.IBFExtraSixSequentialReady.forall_take _ 38 _ (IBFOffsetTwoCanIn.IBFOffsetTwoCanIn.equations view))(certificate extra b0 b1 b2)).
Qed.
Theorem actual_ready{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(extra:bool):
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 (if extra then 1 else 0) ->
 Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 6 ->
 Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 nth false(Store.acc 46500%num(ActualRegisterLane.ActualRegisterLane.lane_store view))3=true ->
 Store.acc 46318%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>State Effective Ordinary Input Sequential.
 have[LoadType Load]:=actual_load view extra State Effective Ordinary Input Sequential.
 have[_ Ready]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 51302%num _
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,110)51302%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 51313%num)(@Eref VarOrder.T 51312%num))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Ready. cbn[LoFirrtl.type_of_fexpr]in Ready.
 rewrite LoadType(IBFFragmentControlTypes.IBFFragmentControlTypes.field_type view 51313%num ltac:(cbn[IBFFragmentControlTypes.IBFFragmentControlTypes.targets List.In];tauto))Load in Ready.
 cbn[LoFirrtl.ebinop_op]in Ready. rewrite !zext0 in Ready.
 change(Store.acc 51302%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(orB(Store.acc 51313%num(ActualRegisterLane.ActualRegisterLane.lane_store view))[::true]))in Ready.
 have OrTrue word:LoCircuit.LoCircuit.fit(Fuint 1)(orB word[::true])=[::true].
 { rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. destruct word as[|bit rest];first reflexivity. by rewrite orB_cons low_cons low0 orbT. }
 by rewrite(IBFQueueReadyRoute.IBFQueueReadyRoute.actual_route view)Ready OrTrue.
Qed.
End IMCExceptionCrossingReady.
