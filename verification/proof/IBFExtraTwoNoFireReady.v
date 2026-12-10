From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require IBFExtraSixSequentialReady IBFNormalFinishStep IBFExtraEffectiveOffset IBFOffsetTwoCanIn IBFOffsetTwoQueueReady IBFQueueReadyRoute DUTIBFControlFields DUTIBFIdleSelection DUTIBFAlignedWords IBFIdleOddNoValid EffectiveWriteIntent ReferenceImmediateMuxSemantics.
Module IBFExtraTwoNoFireReady.
Module Can:=IBFOffsetTwoCanIn.IBFOffsetTwoCanIn.
Module Ready:=IBFOffsetTwoQueueReady.IBFOffsetTwoQueueReady.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module B:=DUTIBFControlFields.DUTIBFControlFields.
Definition load_nodes:=take 38 Can.nodes.
Definition load_front(ordinary b0 b1 b2 b3:bool):=[::
 (51294%num,(Fuint 2,from_nat 2 1));(51406%num,(Fuint 3,from_nat 3 2));
 (51324%num,(Fuint 1,[::ordinary]));(46500%num,(Fuint 4,[::b0;b1;b2;b3]));
 (46570%num,(Fuint 1,[::true]))].
Lemma load_certificate ordinary b0 b1 b2 b3:
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 51312%num(Fuint 1)[::false]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow(load_front ordinary b0 b1 b2 b3)load_nodes)=true.
Proof. destruct ordinary,b0,b1,b2,b3;vm_compute;reflexivity. Qed.
Definition ready_front(can valid ready:bool):=[::(51318%num,(Fuint 1,[::can]));(51312%num,(Fuint 1,[::false]));(46570%num,(Fuint 1,[::true]));(46226%num,(Fuint 1,[::valid]));(46490%num,(Fuint 1,[::ready]))].
Lemma ready_certificate can valid ready:valid&&ready=false ->
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 51302%num(Fuint 1)[::false]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow(ready_front can valid ready)Ready.nodes)=true.
Proof. destruct can,valid,ready;move=>NoFire;try discriminate NoFire;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Ltac field:=apply B.field_type;cbn[B.typed_fields List.In];tauto.
Lemma one_connection sink source position:
 List.In(position,(sink,source))B.connections ->
 TE.vtyp sink(V.view_types view)=Fuint 1 ->exists bit,Store.acc sink(A.lane_store view)=[::bit].
Proof.
 move=>Member Typ.
 have Port:=A.lane_reference_connection view sink source 1(B.connection_pending position sink source Member)Typ.
 have Width:size(Store.acc sink(A.lane_store view))= 1 by rewrite Port P.fit_uint_low size_low.
 exact(EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width).
Qed.
Theorem actual_ready:
 Store.acc 51294%num(A.lane_store view)=from_nat 2 1 ->
 Store.acc 51292%num(A.lane_store view)=from_nat 3 2 ->
 Store.acc 46570%num(A.lane_store view)=[::true] ->
 (lsb(Store.acc 46226%num(A.lane_store view))&&lsb(Store.acc 46490%num(A.lane_store view)))=false ->
 Store.acc 46488%num(A.lane_store view)=[::false] ->
 Store.acc 46318%num(A.lane_store view)=[::false].
Proof.
 move=>State Offset Input NoFire Mask.
 have Effective:=IBFExtraEffectiveOffset.IBFExtraEffectiveOffset.raw_source view State.
 rewrite Offset in Effective.
 have Branch:=A.lane_reference_connection view 46500%num 46499%num 4 ltac:(exact(B.connection_pending 15631 46500%num 46499%num ltac:(cbn[B.connections List.In];tauto)))ltac:(field).
 have BranchWidth:size(Store.acc 46500%num(A.lane_store view))= 4 by rewrite Branch P.fit_uint_low size_low.
 have[b0[b1[b2[b3 BranchWord]]]]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_four _ BranchWidth.
 have[OrdinaryType[word[Value Sink]]]:=M.equation view(76,7)51324%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 51527%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))Logic.eq_refl Logic.eq_refl.
 change(TE.vtyp 51324%num(V.view_types view)=Fuint 1)in OrdinaryType.
 have OrdinaryWidth:size(Store.acc 51324%num(A.lane_store view))= 1 by rewrite Sink P.fit_uint_low size_low.
 have[ordinary Ordinary]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ OrdinaryWidth.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(V.view_types view)(A.lane_store view)(load_front ordinary b0 b1 b2 b3).
 { unfold load_front.
   constructor;first exact(conj(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)State).
   constructor;first exact(conj(DUTIBFAlignedWords.DUTIBFAlignedWords.field_type view 51406%num(Fuint 3)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto))Effective).
   constructor;first exact(conj OrdinaryType Ordinary).
   constructor;first exact(conj(B.field_type view 46500%num(Fuint 4)ltac:(cbn[B.typed_fields List.In];tauto))BranchWord).
   constructor;first exact(conj(B.field_type view 46570%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))Input). constructor. }
 have[LoadType Load]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound(load_front ordinary b0 b1 b2 b3)load_nodes 51312%num(Fuint 1)[::false]choices phase[::](V.view_types view)(A.lane_store view)Front(IBFExtraSixSequentialReady.IBFExtraSixSequentialReady.forall_take _ 38 _(Can.equations view))(load_certificate ordinary b0 b1 b2 b3).
 have CanType:=IBFNormalFinishStep.IBFNormalFinishStep.actual_type view 51341%num ltac:(cbn[IBFNormalFinishStep.IBFNormalFinishStep.type_targets List.In];tauto).
 have[MaskedType[masked[MaskedValue MaskedSink]]]:=M.equation view(77,83)51318%num(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51341%num))Logic.eq_refl Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in MaskedType,MaskedSink. rewrite CanType in MaskedType,MaskedSink.
 have MaskedWidth:size(Store.acc 51318%num(A.lane_store view))= 1 by rewrite MaskedSink P.fit_uint_low size_low.
 have[can CanWord]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ MaskedWidth.
 have[valid ValidWord]:=one_connection 46226%num 51301%num 9979 ltac:(cbn[B.connections List.In];tauto)ltac:(field).
 have[ready ReadyWord]:=one_connection 46490%num 46489%num 15636 ltac:(cbn[B.connections List.In];tauto)ltac:(field).
 rewrite ValidWord ReadyWord /= in NoFire.
 have Expanded:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(V.view_types view)(A.lane_store view)(ready_front can valid ready).
 { unfold ready_front. constructor;first exact(conj MaskedType CanWord).
   constructor;first exact(conj LoadType Load).
   constructor;first exact(conj(B.field_type view 46570%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))Input).
   constructor;first exact(conj(B.field_type view 46226%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))ValidWord).
   constructor;first exact(conj(B.field_type view 46490%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))ReadyWord). constructor. }
 have[_ ReadyValue]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound(ready_front can valid ready)Ready.nodes 51302%num(Fuint 1)[::false]choices phase[::](V.view_types view)(A.lane_store view)Expanded(Ready.equations view)(ready_certificate can valid ready NoFire).
 by rewrite(IBFQueueReadyRoute.IBFQueueReadyRoute.actual_route view)ReadyValue.
Qed.
End Actual.
Print Assumptions actual_ready.
End IBFExtraTwoNoFireReady.
