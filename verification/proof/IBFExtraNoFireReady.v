From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require IBFExtraNoFireClassification IBFExtraTwoInverseControl IBFExtraTwoInverseStep IBFExtraTwoNoFireReady IBFOffsetTwoCanIn IBFOffsetTwoQueueReady IBFQueueReadyRoute IBFNormalFinishStep IBFExtraSixSequentialReady IBFIdleOddNoValid DUTIBFControlFields DUTIBFIdleSelection EffectiveWriteIntent ReferenceImmediateMuxSemantics.
Module IBFExtraNoFireReady.
Module N:=IBFExtraNoFireClassification.IBFExtraNoFireClassification.
Module I:=IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.
Module Common:=IBFExtraTwoInverseStep.IBFExtraTwoInverseStep.
Module Z:=IBFExtraTwoNoFireReady.IBFExtraTwoNoFireReady.
Module Can:=IBFOffsetTwoCanIn.IBFOffsetTwoCanIn.
Module Ready:=IBFOffsetTwoQueueReady.IBFOffsetTwoQueueReady.
Module VF:=ValueFlowCertificates.ValueFlowCertificates.
Module VT:=ValueFlowTypedTargets.ValueFlowTypedTargets.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module B:=DUTIBFControlFields.DUTIBFControlFields.
Definition nodes:=take 8(drop 30 Can.nodes).
Definition front b0 b1 b2 b3:=[::(51294%num,(Fuint 2,from_nat 2 1));(51400%num,(Fuint 1,[::false]));(51396%num,(Fuint 1,[::false]));(46570%num,(Fuint 1,[::true]));(46500%num,(Fuint 4,[::b0;b1;b2;b3]))].
Lemma load_certificate b0 b1 b2 b3:VT.check_typed_value_target 51312%num(Fuint 1)[::false](VF.run_value_flow(front b0 b1 b2 b3)nodes)=true.
Proof. destruct b0,b1,b2,b3;vm_compute;reflexivity. Qed.
Lemma forall_drop{X:Type}(Pred:X->Prop)n xs:List.Forall Pred xs ->List.Forall Pred(drop n xs).
Proof. elim:n xs=>[|n IH][|x xs]//=;move=>All;inversion All;subst;by apply IH. Qed.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp VF.run_value_flow VT.check_typed_value_target.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma input_true_zero sink left position leftpos:
 ReferenceAddPathTypeMembers.reference_type_position_statement position=@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T left)(@Eref VarOrder.T 46570%num)) ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position leftpos=true ->
 (exists body,ReferenceAddPathTypeMembers.reference_type_position_statement leftpos=@Snode VarOrder.T left body) ->
 TE.vtyp left(V.view_types view)=Fuint 1 ->
 Store.acc 46570%num(A.lane_store view)=[::true] ->is_zero(Store.acc sink(A.lane_store view))=true ->
 Store.acc left(A.lane_store view)=[::false].
Proof.
 move=>Row Valid LeftValid[body LeftRow]LT Input Zero.
 have Width:=Common.node_size view left body leftpos 1 LeftRow LeftValid LT.
 have[a Word]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view position sink _ Row Valid)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LT(B.field_type view 46570%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))!P.value_ref Input Word in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value.
 rewrite Value in Zero. destruct a;first discriminate Zero. exact Word.
Qed.
Theorem special_false:
 Store.acc 51294%num(A.lane_store view)=from_nat 2 1 ->
 (lsb(Store.acc 46226%num(A.lane_store view))&&lsb(Store.acc 46490%num(A.lane_store view)))=false ->
 Store.acc 46488%num(A.lane_store view)=[::false] ->
 Store.acc 46570%num(A.lane_store view)=[::true] ->
 is_zero(Store.acc 46571%num(A.lane_store view))=true ->
 Store.acc 51294%num(C.next_registers(V.view_state view))=from_nat 2 1 ->
 Store.acc 51400%num(A.lane_store view)=[::false] /\Store.acc 51396%num(A.lane_store view)=[::false].
Proof.
 move=>State NoFire Mask Input Reset Idle.
 have Rule:=N.actual_next view State NoFire Mask. rewrite Idle Reset /N.candidate in Rule.
 have Both:is_zero(Store.acc 51391%num(A.lane_store view))&&is_zero(Store.acc 51397%num(A.lane_store view))=true.
 { case:(is_zero(Store.acc 51391%num(A.lane_store view)))in Rule|-*;case:(is_zero(Store.acc 51397%num(A.lane_store view)))in Rule|-*;try discriminate Rule;reflexivity. }
 move/andP:Both=>[Jump Special]. split.
 - exact(input_true_zero 51397%num 51400%num(77,35)(76,50)Logic.eq_refl Logic.eq_refl Logic.eq_refl ltac:(eexists;reflexivity)(I.actual_type view 51400%num(Fuint 1)ltac:(cbn[I.fields List.In];tauto))Input Special).
 - exact(input_true_zero 51391%num 51396%num(77,41)(76,55)Logic.eq_refl Logic.eq_refl Logic.eq_refl ltac:(eexists;reflexivity)(I.actual_type view 51396%num(Fuint 1)ltac:(cbn[I.fields List.In];tauto))Input Jump).
Qed.
Theorem actual_load_false:
 Store.acc 51294%num(A.lane_store view)=from_nat 2 1 ->
 (lsb(Store.acc 46226%num(A.lane_store view))&&lsb(Store.acc 46490%num(A.lane_store view)))=false ->
 Store.acc 46488%num(A.lane_store view)=[::false] ->Store.acc 46570%num(A.lane_store view)=[::true] ->
 is_zero(Store.acc 46571%num(A.lane_store view))=true ->
 Store.acc 51294%num(C.next_registers(V.view_state view))=from_nat 2 1 ->
 TE.vtyp 51312%num(V.view_types view)=Fuint 1 /\Store.acc 51312%num(A.lane_store view)=[::false].
Proof.
 move=>State NoFire Mask Input Reset Idle.
 have[Special Jump]:=special_false State NoFire Mask Input Reset Idle.
 have Branch:=A.lane_reference_connection view 46500%num 46499%num 4 ltac:(eapply B.connection_pending;cbn[B.connections List.In];tauto)ltac:(apply B.field_type;cbn[B.typed_fields List.In];tauto).
 have Width:size(Store.acc 46500%num(A.lane_store view))= 4 by rewrite Branch P.fit_uint_low size_low.
 have[b0[b1[b2[b3 Word]]]]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_four _ Width.
 have Front:VF.frontier_facts(V.view_types view)(A.lane_store view)(front b0 b1 b2 b3).
 { unfold front. constructor;first exact(conj(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)State).
   constructor;first exact(conj(I.actual_type view 51400%num(Fuint 1)ltac:(cbn[I.fields List.In];tauto))Special).
   constructor;first exact(conj(I.actual_type view 51396%num(Fuint 1)ltac:(cbn[I.fields List.In];tauto))Jump).
   constructor;first exact(conj(B.field_type view 46570%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))Input).
   constructor;first exact(conj(B.field_type view 46500%num(Fuint 4)ltac:(cbn[B.typed_fields List.In];tauto))Word). constructor. }
 exact(VT.checked_typed_value_target_sound _ _ _ _ _ choices phase[::](V.view_types view)(A.lane_store view)Front
 (IBFExtraSixSequentialReady.IBFExtraSixSequentialReady.forall_take _ 8 _ (forall_drop _ 30 _(Can.equations view)))(load_certificate b0 b1 b2 b3)).
Qed.
Lemma ready_from_no_fire:
 Store.acc 46570%num(A.lane_store view)=[::true] ->
 (lsb(Store.acc 46226%num(A.lane_store view))&&lsb(Store.acc 46490%num(A.lane_store view)))=false ->
 Store.acc 51312%num(A.lane_store view)=[::false] ->Store.acc 46318%num(A.lane_store view)=[::false].
Proof.
 move=>Input NoFire Load.
 have CanType:=IBFNormalFinishStep.IBFNormalFinishStep.actual_type view 51341%num ltac:(cbn[IBFNormalFinishStep.IBFNormalFinishStep.type_targets List.In];tauto).
 have[MaskedType[masked[MaskedValue MaskedSink]]]:=M.equation view(77,83)51318%num(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51341%num))Logic.eq_refl Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in MaskedType,MaskedSink. rewrite CanType in MaskedType,MaskedSink.
 have Width:size(Store.acc 51318%num(A.lane_store view))= 1 by rewrite MaskedSink P.fit_uint_low size_low.
 have[can CanWord]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width.
 have[valid ValidWord]:=Z.one_connection view 46226%num 51301%num 9979 ltac:(cbn[B.connections List.In];tauto)ltac:(apply B.field_type;cbn[B.typed_fields List.In];tauto).
 have[ready ReadyWord]:=Z.one_connection view 46490%num 46489%num 15636 ltac:(cbn[B.connections List.In];tauto)ltac:(apply B.field_type;cbn[B.typed_fields List.In];tauto).
 rewrite ValidWord ReadyWord /= in NoFire.
 have Front:VF.frontier_facts(V.view_types view)(A.lane_store view)(Z.ready_front can valid ready).
 { unfold Z.ready_front. constructor;first exact(conj MaskedType CanWord).
   constructor;first exact(conj(IBFNormalFinishStep.IBFNormalFinishStep.actual_type view 51312%num ltac:(cbn[IBFNormalFinishStep.IBFNormalFinishStep.type_targets List.In];tauto))Load).
   constructor;first exact(conj(B.field_type view 46570%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))Input).
   constructor;first exact(conj(B.field_type view 46226%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))ValidWord).
   constructor;first exact(conj(B.field_type view 46490%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))ReadyWord). constructor. }
 have[_ Value]:=VT.checked_typed_value_target_sound _ _ _ _ _ choices phase[::](V.view_types view)(A.lane_store view)Front(Ready.equations view)(Z.ready_certificate can valid ready NoFire).
 by rewrite(IBFQueueReadyRoute.IBFQueueReadyRoute.actual_route view)Value.
Qed.
Theorem actual_ready:
 Store.acc 51294%num(A.lane_store view)=from_nat 2 1 ->
 (lsb(Store.acc 46226%num(A.lane_store view))&&lsb(Store.acc 46490%num(A.lane_store view)))=false ->
 Store.acc 46488%num(A.lane_store view)=[::false] ->Store.acc 46570%num(A.lane_store view)=[::true] ->
 is_zero(Store.acc 46571%num(A.lane_store view))=true ->
 Store.acc 51294%num(C.next_registers(V.view_state view))=from_nat 2 1 ->
 Store.acc 46318%num(A.lane_store view)=[::false].
Proof.
 move=>State NoFire Mask Input Reset Idle.
 exact(ready_from_no_fire Input NoFire(proj2(actual_load_false State NoFire Mask Input Reset Idle))).
Qed.
End Actual.
Print Assumptions actual_ready.
End IBFExtraNoFireReady.
