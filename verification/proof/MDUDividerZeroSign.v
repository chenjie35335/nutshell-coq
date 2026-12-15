From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require UIntForwardingFacts MDUDividerCaptureFields MDUDividerRequestMagnitudes MDUDividerPortTransport MDUMultiplierOutputSelection ValueFlowTypedTargets ParameterizedRFTransitionCone.
Module MDUDividerZeroSign.







Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18214;lo_module_0_stmt_18215;lo_module_0_stmt_18216].
Definition frontier bit:seq(VarOrder.T*(fgtyp*bits)):=[::(44879%num,(Fuint 1,[::bit]));(44878%num,(Fuint 1,[::false]));(44552%num,(Fuint 1,[::true]))].
Lemma certificate bit:ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 44875%num(Fuint 1)[::false](ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier bit)nodes)=true.
Proof. destruct bit;vm_compute;reflexivity. Qed.
Lemma tags:all(fun st=>match st with Snode _ _=>true|_=>false end)nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma included:List.Forall(fun st=>List.In st MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements)nodes.
Proof. unfold nodes. repeat(apply List.Forall_cons;[cbn[MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto|]). constructor. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem bsign_zero:
 Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 TE.vtyp 44878%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 44878%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Zero.
 have[BitType BitValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.MDUDividerCaptureFields.equation view 44882%num(@Eprim_unop VarOrder.T(Uextr 63 63)(@Eref VarOrder.T 44388%num))ltac:(cbn[MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 change(TE.vtyp 44882%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in BitType.
 have BitZero:Store.acc 44882%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { change(Store.acc 44882%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 63 63(Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in BitValue.
   by rewrite BitValue Zero /extract low_zeros high_zeros. }
 have SignType:=MDUDividerCaptureFields.MDUDividerCaptureFields.field_type view 44386%num(Fuint 1)ltac:(cbn[MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto).
 have[Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.MDUDividerCaptureFields.equation view 44878%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 44882%num)(@Eref VarOrder.T 44386%num))ltac:(cbn[MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Typ,Value.
 rewrite BitType SignType in Typ,Value. rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref BitZero in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value.
 change(Store.acc 44878%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(andB[::false](Store.acc 44386%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
 have Off:forall word,LoCircuit.LoCircuit.fit(Fuint 1)(andB[::false]word)=[::false].
 { move=>word. rewrite UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB. reflexivity. }
 split;first exact Typ. by rewrite Value Off.
Qed.
Theorem divzero_true:
 Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 TE.vtyp 44552%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\Store.acc 44552%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Zero.
 have PT:=MDUDividerCaptureFields.MDUDividerCaptureFields.field_type view 44388%num(Fuint 64)ltac:(cbn[MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto).
 have[Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.MDUDividerCaptureFields.equation view 44552%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 44388%num)(@Econst VarOrder.T(Fuint 64)(zeros 64)))ltac:(cbn[MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite PT ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Zero in Value.
 split;first exact Typ. exact Value.
Qed.
Theorem quotient_sign_zero:
 Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->Store.acc 44875%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Zero. have[BT BV]:=bsign_zero Zero. have[DT DV]:=divzero_true Zero.
 have AT:=MDUDividerCaptureFields.MDUDividerCaptureFields.target_type view 44879%num(Fuint 1)ltac:(cbn[MDUDividerCaptureFields.MDUDividerCaptureFields.targets List.In];tauto).
 have[Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.MDUDividerCaptureFields.equation view 44879%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 44885%num)(@Eref VarOrder.T 44386%num))ltac:(cbn[MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite -Typ AT in Value.
 have[bit Bit]:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.bit_of_fit(LoCircuit.LoCircuit.value(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 44885%num)(@Eref VarOrder.T 44386%num))(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 rewrite Bit in Value.
 have Facts:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier bit).
 { constructor;first exact(conj AT Value). constructor;first exact(conj BT BV). constructor;first exact(conj DT DV). constructor. }
 have Equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
 { apply List.Forall_forall. move=>st Member.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags Member.
   have InB:=(proj1(List.Forall_forall _ _)included)st Member.
   destruct st;try discriminate Tag. exact(MDUDividerCaptureFields.MDUDividerCaptureFields.equation view _ _ InB). }
 exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)Facts Equations(certificate bit))).
Qed.
End Actual.
Theorem same_receipt_zero_sign choices k states tokens stores current previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->
 MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req=0%Z ->
 Store.acc 44503%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Ghost Current Zero.
 have[_[Saved _]]:=MDUDividerRequestData.MDUDividerRequestData.history_data choices k states tokens stores current Ghost previous inputs view req Current.
 have PortZero:=proj1(MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor_zero_port choices k states tokens stores current previous inputs view req Ghost Current)Zero.
 have[_[Port _]]:=MDUDividerPortTransport.MDUDividerPortTransport.same_receipt_ports choices k states tokens stores current previous inputs view req Ghost Current.
 have[Born _]:=MDUDividerRequestGhost.MDUDividerRequestGhost.history_sources choices k states tokens stores current Ghost req Current.
 destruct Born as[birth[ss[ts[ms[pp[ii[launch_view[History Facts]]]]]]]].
 have Launch:=proj1(proj2 Facts). rewrite Launch in Saved,Port.
 have LaunchZero:Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store launch_view)=zeros 64 by rewrite Port.
 by rewrite Saved(quotient_sign_zero launch_view LaunchZero).
Qed.
Print Assumptions quotient_sign_zero.
Print Assumptions same_receipt_zero_sign.
End MDUDividerZeroSign.
