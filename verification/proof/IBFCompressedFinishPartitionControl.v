From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require DUTIBFIdleTransition DUTIBFStateBindings DUTIBFControlFields DUTIBFIdleSelection DUTIBFAlignedWords DUTFrontendPipelineBits IBFIdleOddNoValid ParameterizedRFTransitionCone ReferenceImmediateMuxSemantics.
Module IBFCompressedFinishPartitionControl.








Definition frontier(extra upper b0 b1 b2 b3 iv:bool):=[::
 (51294%num,(Fuint 2,from_nat 2(if extra then 1 else 0)));
 (51406%num,(Fuint 3,from_nat 3(if upper then 4 else 0)));
 (51324%num,(Fuint 1,[::true]));(46500%num,(Fuint 4,[::b0;b1;b2;b3]));
 (46570%num,(Fuint 1,[::iv]));(46226%num,(Fuint 1,[::true]));
 (46490%num,(Fuint 1,[::true]));(46488%num,(Fuint 1,[::false]))].
Inductive fact:=NextIdle|CanSequential|StateIdle|StateExtra.
Definition target k:VarOrder.T:=match k with NextIdle=>51293%num|CanSequential=>51410%num|StateIdle=>51345%num|StateExtra=>51363%num end.
Definition width k:=match k with NextIdle=>2|_=>1 end.
Definition expected k extra b0:=match k with NextIdle=>from_nat 2(if b0 then 0 else 1)|CanSequential=>[::b0]|StateIdle=>[::~~extra]|StateExtra=>[::extra]end.
Lemma certificate k extra upper b0 b1 b2 b3 iv:
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target(target k)(Fuint(width k))(expected k extra b0)
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier extra upper b0 b1 b2 b3 iv)NutProof.DUTIBFIdleTransition.DUTIBFIdleTransition.nodes)=true.
Proof. destruct k,extra,upper,b0,b1,b2,b3,iv;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Theorem actual_fact{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k extra upper b0 b1 b2 b3 iv:
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier extra upper b0 b1 b2 b3 iv) ->
 TE.vtyp(target k)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint(width k) /\Store.acc(target k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=expected k extra b0.
Proof.
 move=>Front. exact(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound(frontier extra upper b0 b1 b2 b3 iv)NutProof.DUTIBFIdleTransition.DUTIBFIdleTransition.nodes(target k)(Fuint(width k))(expected k extra b0)choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)Front(NutProof.DUTIBFIdleTransition.DUTIBFIdleTransition.equations view)(certificate k extra upper b0 b1 b2 b3 iv)).
Qed.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac typ:=apply(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view);cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto.
Ltac pending:=eapply NutProof.DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto.
Theorem actual_frontier extra upper:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3(if upper then 4 else 0) ->
 Store.acc 51324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=true ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 exists b0 b1 b2 b3 iv,ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier extra upper b0 b1 b2 b3 iv).
Proof.
 move=>State Offset Ordinary Fire Mask.
 have[iv IV]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 46570%num 46569%num ltac:(pending)ltac:(typ).
 have[ov OV]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 46226%num 51301%num ltac:(pending)ltac:(typ).
 have[ready Ready]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 46490%num 46489%num ltac:(pending)ltac:(typ).
 rewrite OV Ready /= in Fire. destruct ov,ready;try discriminate Fire.
 have Branch:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46500%num 46499%num 4 ltac:(pending)ltac:(typ).
 have BW:size(Store.acc 46500%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 4 by rewrite Branch NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[b0[b1[b2[b3 Word]]]]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_four _ BW.
 have[OrdinaryType _]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,7)51324%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 51527%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))Logic.eq_refl Logic.eq_refl.
 change(TE.vtyp 51324%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in OrdinaryType.
 exists b0,b1,b2,b3,iv. unfold frontier.
 constructor;first exact(conj(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)State).
 constructor;first exact(conj(DUTIBFAlignedWords.DUTIBFAlignedWords.field_type view 51406%num(Fuint 3)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto))Offset).
 constructor;first exact(conj OrdinaryType Ordinary).
 constructor;first exact(conj(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46500%num(Fuint 4)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))Word).
 constructor;first exact(conj(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46570%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))IV).
 constructor;first exact(conj(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46226%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))OV).
 constructor;first exact(conj(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46490%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))Ready).
 constructor;first exact(conj(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46488%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))Mask).
 constructor.
Qed.
Theorem actual_retained_control extra upper:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3(if upper then 4 else 0) ->
 Store.acc 51324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=true ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 nth false(Store.acc 46500%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))0=false ->
 Store.acc 51293%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1 /\
 Store.acc 51410%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>State Offset Compressed Fire Mask First.
 have[b0[b1[b2[b3[iv Front]]]]]:=actual_frontier extra upper State Offset Compressed Fire Mask.
 have[_ Branch]:=(proj1(List.Forall_forall _ _)Front)(46500%num,(Fuint 4,[::b0;b1;b2;b3]))ltac:(cbn[frontier List.In];tauto).
 rewrite Branch /= in First. subst b0.
 split.
 - exact(proj2(actual_fact view NextIdle extra upper false b1 b2 b3 iv Front)).
 - exact(proj2(actual_fact view CanSequential extra upper false b1 b2 b3 iv Front)).
Qed.
Theorem actual_branch_finish extra upper:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3(if upper then 4 else 0) ->
 Store.acc 51324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=true ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 nth false(Store.acc 46500%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))0=true ->
 Store.acc 51294%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 0.
Proof.
 move=>State Offset Ordinary Fire Mask First.
 have[b0[b1[b2[b3[iv Front]]]]]:=actual_frontier extra upper State Offset Ordinary Fire Mask.
 have[_ Branch]:=(proj1(List.Forall_forall _ _)Front)(46500%num,(Fuint 4,[::b0;b1;b2;b3]))ltac:(cbn[frontier List.In];tauto).
 rewrite Branch /= in First. subst b0.
 have[ControlType Control]:=actual_fact view NextIdle extra upper true b1 b2 b3 iv Front.
 have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view 51294%num 2 46572%num NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_suffix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_reg_member NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_before NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_after.
 rewrite(firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody 51294%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Logic.eq_refl)in Value.
 unfold NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body in Value. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite ControlType !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Control in Value.
 change(Some(if ~~is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 2 0 else from_nat 2 0)=Some word)in Value.
 rewrite if_same in Value. injection Value as Word. by rewrite Next -Word.
Qed.
End Actual.
Print Assumptions actual_retained_control.
Print Assumptions actual_branch_finish.
End IBFCompressedFinishPartitionControl.
