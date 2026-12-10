From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTIBFInputTypes IBFExtraTwoInverseControl IBFExtraTwoInverseClock IBFExtraTwoFireInverse IBF101ProtocolBindings IMCFCaptureControlFacts CFNoCaptureControlFacts IBFOffsetReachableShape IBFOffsetRegisterBindings DUTIBFStateBindings DUTFrontendPipelineBits DUTFrontendPipelineFields DUTIBFControlFields IBFIdleOddNoValid DUTIBFIdleSelection DUTIBFAlignedWords IBFExtraEffectiveOffset IBFExtraOffsetRegisterStep RFInitializationBase FetchRedirectCancellation.
Module IBFExtraTwoInverseStep.
Module I:=IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.
Module K:=IBFExtraTwoInverseClock.IBFExtraTwoInverseClock.
Module X:=IBFExtraTwoFireInverse.IBFExtraTwoFireInverse.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module N:=CFNoCaptureControlFacts.CFNoCaptureControlFacts.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module E:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module B:=DUTIBFControlFields.DUTIBFControlFields.
Module ST:=DUTIBFStateBindings.DUTIBFStateBindings.
Module O:=IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma next_state_size{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 size(Store.acc 51294%num(C.next_registers(V.view_state view)))= 2.
Proof.
 have[word[Value Next]]:=A.lane_driver_value view 51294%num 2 46572%num ST.state_decl_prefix ST.state_decl_suffix ST.state_drive_prefix ST.state_drive_suffix ST.state_driver_body ST.state_decl_split ST.state_drive_split ST.state_reg_member ST.state_decl_before ST.state_decl_after ST.state_drive_after.
 by rewrite Next P.fit_uint_low size_low.
Qed.
Theorem state_size choices initial whole current records:
 S.execution choices initial whole current records ->
 size(Store.acc 51294%num(A.lane_store(E.actual choices current)))= 2.
Proof.
 move=>Execution. destruct Execution as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past Link Eval].
 - have[root[Root[_ Zero]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs initial lo_module_0_ports lo_module_0_stmts 51294%num 2 46572%num ST.state_decl_prefix ST.state_decl_suffix Logic.eq_refl ST.state_decl_split ST.state_decl_after IBFExtraOffsetRegisterStep.IBFExtraOffsetRegisterStep.state_pending_frame Init.
   change(size(Store.acc 51294%num(A.lane_store view))= 2).
   rewrite(A.lane_current_carry view 51294%num 2 46572%num ST.state_decl_prefix ST.state_decl_suffix root Root ST.state_decl_split ST.state_decl_after IBFExtraOffsetRegisterStep.IBFExtraOffsetRegisterStep.state_pending_frame)Zero.
   exact(size_nseq _ _).
 - destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
   change(size(Store.acc 51294%num(A.lane_store v1))= 2).
   rewrite(A.lane_current_carry v1 51294%num 2 46572%num ST.state_decl_prefix ST.state_decl_suffix(V.view_state v0)(V.view_root v0)ST.state_decl_split ST.state_decl_after IBFExtraOffsetRegisterStep.IBFExtraOffsetRegisterStep.state_pending_frame).
   exact(next_state_size v0).
Qed.
Theorem next_guards{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 51294%num(C.next_registers(V.view_state view))=from_nat 2 1 ->
 Store.acc 51292%num(C.next_registers(V.view_state view))=from_nat 3 2 ->
 is_zero(Store.acc 1343%num(A.lane_store view))=true /\is_zero(Store.acc 47254%num(A.lane_store view))=true /\
 Store.acc 46488%num(A.lane_store view)=[::false].
Proof.
 move=>NextState NextOffset.
 have[Reset _]:=K.next_control view NextState NextOffset.
 have Alias:=A.lane_reference_connection view 46571%num 1343%num 1 ltac:(apply F.reset_pending;cbn[F.reset_statements List.In];tauto)
 ltac:(apply IBF101ProtocolBindings.IBF101ProtocolBindings.field_type;cbn[IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto).
 have[reset ResetWord]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 1343%num 2%num
 ltac:(apply DUTFrontendPipelineFields.DUTFrontendPipelineFields.statement_pending;cbn[DUTFrontendPipelineFields.DUTFrontendPipelineFields.statements List.In];tauto)
 ltac:(apply DUTFrontendPipelineFields.DUTFrontendPipelineFields.field_type;cbn[DUTFrontendPipelineFields.DUTFrontendPipelineFields.typed_fields List.In];tauto).
 have FrontReset:is_zero(Store.acc 1343%num(A.lane_store view))=true.
 { rewrite Alias ResetWord in Reset. destruct reset;first discriminate Reset. by rewrite ResetWord. }
 have[mask Mask]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 46488%num 46487%num
 ltac:(eapply B.connection_pending;cbn[B.connections List.In];tauto)
 ltac:(apply B.field_type;cbn[B.typed_fields List.In];tauto).
 have MaskClear:Store.acc 46488%num(A.lane_store view)=[::false].
 { destruct mask;last exact Mask.
   have Idle:=IBFRedirectStateCancellation.IBFRedirectStateCancellation.masked_next_idle view Mask.
   rewrite NextState in Idle. discriminate Idle. }
 have[_[Flush MaskRoute]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes view.
 have Redirect:is_zero(Store.acc 46584%num(A.lane_store view))=true.
 { rewrite MaskRoute in MaskClear. case R:(is_zero(Store.acc 46584%num(A.lane_store view)));first reflexivity.
   rewrite R in MaskClear. discriminate MaskClear. }
 split;first exact FrontReset. split;last exact MaskClear. by rewrite Flush Redirect.
Qed.
Lemma node_size{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)id body position width:
 ReferenceAddPathTypeMembers.reference_type_position_statement position=@Snode VarOrder.T id body ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 TE.vtyp id(V.view_types view)=Fuint width ->size(Store.acc id(A.lane_store view))=width.
Proof.
 move=>Row Valid Typ. have[NT[word[Value Sink]]]:=M.equation view position id body Row Valid.
 rewrite Sink -NT Typ P.fit_uint_low size_low. reflexivity.
Qed.
Theorem capturing_excludes choices initial whole current records which:
 S.execution choices initial whole current records ->D.domain choices initial whole ->
 F.capturing(A.lane_store(E.actual choices current)) ->
 Store.acc 51294%num(A.lane_store(E.actual choices current))=from_nat 2(X.code which) ->
 ~(Store.acc 51293%num(A.lane_store(E.actual choices current))=from_nat 2 1 /\Store.acc 51291%num(A.lane_store(E.actual choices current))=from_nat 3 2).
Proof.
 move=>Run Domain Capture State.
 have[Valid[Ready[Ordinary[Input[Mask Other]]]]]:=F.actual_capture choices initial whole current records Run Domain Capture.
 have[o0[o1[o2 OldWord]]]:=IBFOffsetReachableShape.IBFOffsetReachableShape.actual_shape choices initial whole current records Run.
 have EffType:=DUTIBFAlignedWords.DUTIBFAlignedWords.field_type(E.actual choices current)51406%num(Fuint 3)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto).
 have EffWidth:=node_size(E.actual choices current)51406%num _ (75,115)3 Logic.eq_refl Logic.eq_refl EffType.
 have EffectiveShape:exists e0 e1 e2,Store.acc 51406%num(A.lane_store(E.actual choices current))=[::e0;e1;e2].
 { destruct(Store.acc 51406%num(A.lane_store(E.actual choices current)))as[|e0[|e1[|e2[|e3 rest]]]];cbn in EffWidth;try discriminate EffWidth. exists e0,e1,e2. reflexivity. }
 destruct EffectiveShape as[e0[e1[e2 Effective]]].
 have Branch:=A.lane_reference_connection(E.actual choices current)46500%num 46499%num 4 ltac:(eapply B.connection_pending;cbn[B.connections List.In];tauto)ltac:(apply B.field_type;cbn[B.typed_fields List.In];tauto).
 have BW:size(Store.acc 46500%num(A.lane_store(E.actual choices current)))= 4 by rewrite Branch P.fit_uint_low size_low.
 have[b0[b1[b2[b3 BranchWord]]]]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_four _ BW.
 have EWord:Store.acc 51406%num(A.lane_store(E.actual choices current))=(if which is X.Extra then[::o0;o1;o2]else[::e0;e1;e2]).
 { destruct which;try exact Effective.
   rewrite(IBFExtraEffectiveOffset.IBFExtraEffectiveOffset.raw_source(E.actual choices current)State)OldWord. reflexivity. }
 have[OrdType _]:=M.equation(E.actual choices current)(76,7)51324%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 51527%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))Logic.eq_refl Logic.eq_refl.
 change(TE.vtyp 51324%num(V.view_types(E.actual choices current))=Fuint 1)in OrdType.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(V.view_types(E.actual choices current))(A.lane_store(E.actual choices current))(X.frontier which o0 o1 o2 e0 e1 e2 b0 b1 b2 b3).
 { unfold X.frontier.
   constructor;first exact(conj(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type(E.actual choices current))State).
   constructor;first exact(conj(DUTIBFInputTypes.DUTIBFInputTypes.field_type(E.actual choices current)51292%num(Fuint 3)ltac:(cbn[DUTIBFInputTypes.DUTIBFInputTypes.typed_fields List.In];tauto))OldWord).
   constructor;first exact(conj EffType EWord).
   constructor;first exact(conj OrdType Ordinary).
   constructor;first exact(conj(B.field_type(E.actual choices current)46500%num(Fuint 4)ltac:(cbn[B.typed_fields List.In];tauto))BranchWord).
   constructor;first exact(conj(B.field_type(E.actual choices current)46570%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))Input).
   constructor;first exact(conj(B.field_type(E.actual choices current)46226%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))Valid).
   constructor;first exact(conj(B.field_type(E.actual choices current)46490%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))Ready).
   constructor;first exact(conj(B.field_type(E.actual choices current)46488%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))Mask). constructor. }
 exact(X.actual_excludes(E.actual choices current)which o0 o1 o2 e0 e1 e2 b0 b1 b2 b3 Front).
Qed.
Theorem point_next_pair choices initial whole before after:
 E.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 Store.acc 51294%num(A.lane_store(E.actual choices after))=from_nat 2 1 ->
 Store.acc 51292%num(A.lane_store(E.actual choices after))=from_nat 3 2 ->
 Store.acc 51294%num(C.next_registers(V.view_state(E.actual choices before)))=from_nat 2 1 /\
 Store.acc 51292%num(C.next_registers(V.view_state(E.actual choices before)))=from_nat 3 2.
Proof.
 move=>Link State Offset.
 destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
 split.
 - rewrite -(A.lane_current_carry v1 51294%num 2 46572%num ST.state_decl_prefix ST.state_decl_suffix(V.view_state v0)(V.view_root v0)ST.state_decl_split ST.state_decl_after IBFExtraOffsetRegisterStep.IBFExtraOffsetRegisterStep.state_pending_frame). exact State.
 - rewrite -(A.lane_current_carry v1 51292%num 3 46572%num O.offset_decl_prefix O.offset_decl_suffix(V.view_state v0)(V.view_root v0)O.offset_decl_split O.offset_decl_after O.offset_pending_frame). exact Offset.
Qed.
Theorem predecessor choices initial whole before after records:
 S.execution choices initial whole before records ->D.domain choices initial whole ->
 E.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 Store.acc 51294%num(A.lane_store(E.actual choices after))=from_nat 2 1 ->
 Store.acc 51292%num(A.lane_store(E.actual choices after))=from_nat 3 2 ->
 (Store.acc 51294%num(A.lane_store(E.actual choices before))=from_nat 2 2 /\F.capturing(A.lane_store(E.actual choices before))) \/
 (Store.acc 51294%num(A.lane_store(E.actual choices before))=from_nat 2 1 /\
 Store.acc 51292%num(A.lane_store(E.actual choices before))=from_nat 3 2 /\
 is_zero(Store.acc 1343%num(A.lane_store(E.actual choices before)))=true /\
 is_zero(Store.acc 47254%num(A.lane_store(E.actual choices before)))=true /\
 is_zero(Store.acc 47215%num(A.lane_store(E.actual choices before)))=true).
Proof.
 move=>Run Domain Link State Offset.
 have[NS NO]:=point_next_pair choices initial whole before after Link State Offset.
 have[Reset[Flush Mask]]:=next_guards(E.actual choices before)NS NO.
 have[_[CS CO]]:=K.next_control(E.actual choices before)NS NO.
 destruct(N.classify(A.lane_store(E.actual choices before)))as[[ResetBad|FlushBad]|[Capture|[ResetClear[FlushClear NoCapture]]]].
 - congruence.
 - congruence.
 - have Width:=state_size choices initial whole before records Run.
   have Shape:exists a b,Store.acc 51294%num(A.lane_store(E.actual choices before))=[::a;b].
   { destruct(Store.acc 51294%num(A.lane_store(E.actual choices before)))as[|a[|b[|c rest]]];cbn in Width;try discriminate Width. exists a,b. reflexivity. }
   destruct Shape as[a[b Word]]. destruct a,b.
   + exfalso. exact(capturing_excludes choices initial whole before records X.Wait3 Run Domain Capture ltac:(by rewrite Word)(conj CS CO)).
   + exfalso. exact(capturing_excludes choices initial whole before records X.Extra Run Domain Capture ltac:(by rewrite Word)(conj CS CO)).
   + left. split;last exact Capture. exact Word.
   + exfalso. exact(capturing_excludes choices initial whole before records X.Idle Run Domain Capture ltac:(by rewrite Word)(conj CS CO)).
 - have[NoFire _]:=N.actual_no_capture choices initial whole before records Run ResetClear FlushClear NoCapture.
   have[OldState OldOffset]:=K.nofire_predecessor(E.actual choices before)NoFire NS NO.
   rewrite(P.fit_at_width 2 _(state_size choices initial whole before records Run))in OldState.
   rewrite(P.fit_at_width 3 _(IBFOffsetReachableShape.IBFOffsetReachableShape.current_size choices initial whole before records Run))in OldOffset.
   right. exact(conj OldState(conj OldOffset(conj ResetClear(conj FlushClear NoCapture)))).
Qed.
Print Assumptions predecessor.
End IBFExtraTwoInverseStep.
