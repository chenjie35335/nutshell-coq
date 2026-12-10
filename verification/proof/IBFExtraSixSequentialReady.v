From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require IBFOffsetTwoCanIn IBFExtraEffectiveOffset IBFQueueReadyRoute IBFFragmentControlTypes IBFIdleOddNoValid DUTIBFControlFields DUTIBFIdleSelection DUTIBFAlignedWords ReferenceImmediateMuxSemantics ParameterizedRFTransitionCone.
Module IBFExtraSixSequentialReady.
Module Can:=IBFOffsetTwoCanIn.IBFOffsetTwoCanIn.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module B:=DUTIBFControlFields.DUTIBFControlFields.
Definition nodes:=take 38 Can.nodes.
Definition frontier(b0 b1 b2:bool):=[::
 (51294%num,(Fuint 2,from_nat 2 1));(51406%num,(Fuint 3,from_nat 3 6));
 (51324%num,(Fuint 1,[::false]));(46500%num,(Fuint 4,[::b0;b1;b2;true]));
 (46570%num,(Fuint 1,[::true]))].
Lemma certificate b0 b1 b2:
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 51312%num(Fuint 1)[::true]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier b0 b1 b2)nodes)=true.
Proof. destruct b0,b1,b2;vm_compute;reflexivity. Qed.
Lemma forall_take {X:Type}(Pred:X->Prop)n xs:List.Forall Pred xs ->List.Forall Pred(take n xs).
Proof.
 elim:n xs=>[|n IH][|x xs]//=;move=>All;inversion All;subst. constructor;[assumption|by apply IH].
Qed.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Theorem actual_load{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 51294%num(A.lane_store view)=from_nat 2 1 ->
 Store.acc 51292%num(A.lane_store view)=from_nat 3 6 ->
 Store.acc 51324%num(A.lane_store view)=[::false] ->
 Store.acc 46570%num(A.lane_store view)=[::true] ->
 nth false(Store.acc 46500%num(A.lane_store view))3=true ->
 TE.vtyp 51312%num(V.view_types view)=Fuint 1 /\Store.acc 51312%num(A.lane_store view)=[::true].
Proof.
 move=>State Offset Ordinary Input Sequential.
 have Effective:=IBFExtraEffectiveOffset.IBFExtraEffectiveOffset.effective_six view State Offset.
 have Branch:=A.lane_reference_connection view 46500%num 46499%num 4
 ltac:(eapply B.connection_pending;cbn[B.connections List.In];tauto)
 ltac:(apply B.field_type;cbn[B.typed_fields List.In];tauto).
 have Width:size(Store.acc 46500%num(A.lane_store view))= 4 by rewrite Branch P.fit_uint_low size_low.
 have[b0[b1[b2[b3 Word]]]]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_four _ Width.
 rewrite Word /= in Sequential. subst b3.
 have[OrdinaryType _]:=M.equation view(76,7)51324%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 51527%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))Logic.eq_refl Logic.eq_refl.
 change(TE.vtyp 51324%num(V.view_types view)=Fuint 1)in OrdinaryType.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(V.view_types view)(A.lane_store view)(frontier b0 b1 b2).
 { unfold frontier.
   constructor;first exact(conj(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)State).
   constructor;first exact(conj(DUTIBFAlignedWords.DUTIBFAlignedWords.field_type view 51406%num(Fuint 3)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto))Effective).
   constructor;first exact(conj OrdinaryType Ordinary).
   constructor;first exact(conj(B.field_type view 46500%num(Fuint 4)ltac:(cbn[B.typed_fields List.In];tauto))Word).
   constructor;first exact(conj(B.field_type view 46570%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))Input).
   constructor. }
 exact(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound(frontier b0 b1 b2)nodes 51312%num(Fuint 1)[::true]choices phase[::](V.view_types view)(A.lane_store view)Front(forall_take _ 38 _ (Can.equations view))(certificate b0 b1 b2)).
Qed.
Theorem actual_ready{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 51294%num(A.lane_store view)=from_nat 2 1 ->
 Store.acc 51292%num(A.lane_store view)=from_nat 3 6 ->
 Store.acc 51324%num(A.lane_store view)=[::false] ->
 Store.acc 46570%num(A.lane_store view)=[::true] ->
 nth false(Store.acc 46500%num(A.lane_store view))3=true ->
 Store.acc 46318%num(A.lane_store view)=[::true].
Proof.
 move=>State Offset Ordinary Input Sequential.
 have[LoadType Load]:=actual_load view State Offset Ordinary Input Sequential.
 have[_ Ready]:=P.node_legacy choices phase[::]_ _ 51302%num _
 (M.equation view(77,110)51302%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 51313%num)(@Eref VarOrder.T 51312%num))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !P.value_ref in Ready. cbn[LoFirrtl.type_of_fexpr]in Ready.
 rewrite LoadType(IBFFragmentControlTypes.IBFFragmentControlTypes.field_type view 51313%num ltac:(cbn[IBFFragmentControlTypes.IBFFragmentControlTypes.targets List.In];tauto))Load in Ready.
 cbn[LoFirrtl.ebinop_op]in Ready. rewrite !zext0 in Ready.
 change(Store.acc 51302%num(A.lane_store view)=C.fit(Fuint 1)(orB(Store.acc 51313%num(A.lane_store view))[::true]))in Ready.
 have OrTrue word:C.fit(Fuint 1)(orB word[::true])=[::true].
 { rewrite P.fit_uint_low. destruct word as[|bit rest];first reflexivity. by rewrite orB_cons low_cons low0 orbT. }
 by rewrite(IBFQueueReadyRoute.IBFQueueReadyRoute.actual_route view)Ready OrTrue.
Qed.
Print Assumptions actual_ready.
End IBFExtraSixSequentialReady.
