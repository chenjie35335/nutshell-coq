From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require DUTIBFIdleTransition DUTIBFStateBindings DUTIBFControlFields DUTIBFIdleSelection DUTIBFAlignedWords DUTFrontendPipelineBits IBFIdleOddNoValid ParameterizedRFTransitionCone ReferenceImmediateMuxSemantics.
Module IBFOffsetTwoBranchFinishControl.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module B:=DUTIBFControlFields.DUTIBFControlFields.
Module ST:=DUTIBFStateBindings.DUTIBFStateBindings.
Module Old:=DUTIBFIdleTransition.DUTIBFIdleTransition.
Definition frontier(extra b0 b2 b3 iv:bool):=[::
 (51294%num,(Fuint 2,from_nat 2(if extra then 1 else 0)));
 (51406%num,(Fuint 3,from_nat 3 2));
 (51324%num,(Fuint 1,[::false]));(46500%num,(Fuint 4,[::b0;true;b2;b3]));
 (46570%num,(Fuint 1,[::iv]));(46226%num,(Fuint 1,[::true]));
 (46490%num,(Fuint 1,[::true]));(46488%num,(Fuint 1,[::false]))].
Inductive fact:=NextIdle|CanSequential|StateIdle|StateExtra.
Definition target k:VarOrder.T:=match k with NextIdle=>51293%num|CanSequential=>51410%num|StateIdle=>51345%num|StateExtra=>51363%num end.
Definition width k:=match k with NextIdle=>2|_=>1 end.
Definition expected k extra:=match k with NextIdle=>from_nat 2 0|CanSequential=>[::true]|StateIdle=>[::~~extra]|StateExtra=>[::extra]end.
Lemma certificate k extra b0 b2 b3 iv:
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target(target k)(Fuint(width k))(expected k extra)
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier extra b0 b2 b3 iv)Old.nodes)=true.
Proof. destruct k,extra,b0,b2,b3,iv;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Theorem actual_fact{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)k extra b0 b2 b3 iv:
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(V.view_types view)(A.lane_store view)(frontier extra b0 b2 b3 iv) ->
 TE.vtyp(target k)(V.view_types view)=Fuint(width k) /\Store.acc(target k)(A.lane_store view)=expected k extra.
Proof.
 move=>Front. exact(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound(frontier extra b0 b2 b3 iv)Old.nodes(target k)(Fuint(width k))(expected k extra)choices phase[::](V.view_types view)(A.lane_store view)Front(Old.equations view)(certificate k extra b0 b2 b3 iv)).
Qed.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Ltac typ:=apply(B.field_type view);cbn[B.typed_fields List.In];tauto.
Ltac pending:=eapply B.connection_pending;cbn[B.connections List.In];tauto.
Theorem actual_frontier extra:
 Store.acc 51294%num(A.lane_store view)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(A.lane_store view)=from_nat 3 2 ->
 Store.acc 51324%num(A.lane_store view)=[::false] ->
 nth false(Store.acc 46500%num(A.lane_store view))1=true ->
 (lsb(Store.acc 46226%num(A.lane_store view))&&lsb(Store.acc 46490%num(A.lane_store view)))=true ->
 Store.acc 46488%num(A.lane_store view)=[::false] ->
 exists b0 b2 b3 iv,ValueFlowCertificates.ValueFlowCertificates.frontier_facts(V.view_types view)(A.lane_store view)(frontier extra b0 b2 b3 iv).
Proof.
 move=>State Offset Ordinary Branch1 Fire Mask.
 have[iv IV]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 46570%num 46569%num ltac:(pending)ltac:(typ).
 have[ov OV]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 46226%num 51301%num ltac:(pending)ltac:(typ).
 have[ready Ready]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 46490%num 46489%num ltac:(pending)ltac:(typ).
 rewrite OV Ready /= in Fire. destruct ov,ready;try discriminate Fire.
 have Branch:=A.lane_reference_connection view 46500%num 46499%num 4 ltac:(pending)ltac:(typ).
 have BW:size(Store.acc 46500%num(A.lane_store view))= 4 by rewrite Branch P.fit_uint_low size_low.
 have[b0[b1[b2[b3 Word]]]]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_four _ BW.
 rewrite Word /= in Branch1. subst b1.
 have[OrdinaryType _]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,7)51324%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 51527%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))Logic.eq_refl Logic.eq_refl.
 change(TE.vtyp 51324%num(V.view_types view)=Fuint 1)in OrdinaryType.
 exists b0,b2,b3,iv. unfold frontier.
 constructor;first exact(conj(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)State).
 constructor;first exact(conj(DUTIBFAlignedWords.DUTIBFAlignedWords.field_type view 51406%num(Fuint 3)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto))Offset).
 constructor;first exact(conj OrdinaryType Ordinary).
 constructor;first exact(conj(B.field_type view 46500%num(Fuint 4)ltac:(cbn[B.typed_fields List.In];tauto))Word).
 constructor;first exact(conj(B.field_type view 46570%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))IV).
 constructor;first exact(conj(B.field_type view 46226%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))OV).
 constructor;first exact(conj(B.field_type view 46490%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))Ready).
 constructor;first exact(conj(B.field_type view 46488%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))Mask).
 constructor.
Qed.
Theorem actual_next_idle extra:
 Store.acc 51294%num(A.lane_store view)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(A.lane_store view)=from_nat 3 2 ->
 Store.acc 51324%num(A.lane_store view)=[::false] ->
 nth false(Store.acc 46500%num(A.lane_store view))1=true ->
 (lsb(Store.acc 46226%num(A.lane_store view))&&lsb(Store.acc 46490%num(A.lane_store view)))=true ->
 Store.acc 46488%num(A.lane_store view)=[::false] ->
 Store.acc 51294%num(C.next_registers(V.view_state view))=from_nat 2 0.
Proof.
 move=>State Offset Ordinary Branch1 Fire Mask.
 have[b0[b2[b3[iv Front]]]]:=actual_frontier extra State Offset Ordinary Branch1 Fire Mask.
 have[ControlType Control]:=actual_fact view NextIdle extra b0 b2 b3 iv Front.
 have[word[Value Next]]:=A.lane_driver_value view 51294%num 2 46572%num ST.state_decl_prefix ST.state_decl_suffix ST.state_drive_prefix ST.state_drive_suffix ST.state_driver_body ST.state_decl_split ST.state_drive_split ST.state_reg_member ST.state_decl_before ST.state_decl_after ST.state_drive_after.
 rewrite(F.invalid_free_value ST.state_driver_body choices phase[::](F.ConnectionBody 51294%num)(A.lane_store view)(V.view_types view)Logic.eq_refl)in Value.
 unfold ST.state_driver_body in Value. rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite ControlType !P.value_ref P.value_literal Control in Value.
 change(Some(if ~~is_zero(Store.acc 46571%num(A.lane_store view))then from_nat 2 0 else from_nat 2 0)=Some word)in Value.
 rewrite if_same in Value. injection Value as Word. by rewrite Next -Word.
Qed.
End Actual.
Print Assumptions actual_next_idle.
End IBFOffsetTwoBranchFinishControl.
