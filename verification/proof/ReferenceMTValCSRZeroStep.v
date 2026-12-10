From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel ActualRegisterLane LoExpressionFacts.
From NutProof Require ReferenceTValCSRBindings ReferenceMemoryZeroWriteValues ReferenceFrontendIMCSRChoice FrontendIMInstructionDomain MisaNonCSRReferenceStep RFInitializationBase ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutProof Require IMNoExceptionExecutionDomain UIntResetReferenceMuxZero ReferenceMTValNormalZero.
Module ReferenceMTValCSRZeroStep.
Module NE:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module B:=ReferenceTValCSRBindings.ReferenceTValCSRBindings.
Module K:=DUTTValCSRBindings.DUTTValCSRBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Z:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.
Module W:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env TE.vtyp.
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Theorem initial_zero choices inputs states k:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 exists state,C.state_at[::]states=Some state /\Store.acc(B.reg k)(C.current_values state)=zeros 64 /\Store.acc(B.reg k)(C.next_registers state)=zeros 64.
Proof.
 move=>Run. exact(RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts(B.reg k)64 8903%num(B.decl_prefix k)(B.decl_suffix k)(erefl _)(B.decl_split k)(B.decl_after k)(B.pending_frame k)Run).
Qed.
Theorem first_zero choices reset_inputs initial phase inputs states(view:V.edge_view choices phase initial inputs states)k:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->Store.acc(B.reg k)(A.lane_store view)=zeros 64.
Proof.
 move=>Initialize. have[state[Root[_ Next]]]:=initial_zero choices reset_inputs initial k Initialize.
 have Carry:=A.lane_current_carry view(B.reg k)64 8903%num(B.decl_prefix k)(B.decl_suffix k)state Root(B.decl_split k)(B.decl_after k)(B.pending_frame k).
 by rewrite Carry Next.
Qed.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem seed_zero k:is_zero(Store.acc(B.seed k)(A.lane_store view))=true.
Proof. destruct k;cbn[B.seed].
 - have[_ Constant]:=P.node_legacy _ _ _ _ _ 10126%num _ (V.view_nodes view 10126%num(@Econst VarOrder.T(Fuint 64)(zeros 64))ltac:(member))Logic.eq_refl.
   have Zero:is_zero(Store.acc 10126%num(A.lane_store view))=true by rewrite Constant P.value_literal;apply W.zero_fit;exact(zeros_is_zero 64).
   exact(Z.ref_zero view 9805%num 10126%num Zero(V.view_nodes view 9805%num(@Eref VarOrder.T 10126%num)ltac:(member))).
 - have[_ Constant]:=P.node_legacy _ _ _ _ _ 10132%num _ (V.view_nodes view 10132%num(@Econst VarOrder.T(Fuint 64)(zeros 64))ltac:(member))Logic.eq_refl.
   have Zero:is_zero(Store.acc 10132%num(A.lane_store view))=true by rewrite Constant P.value_literal;apply W.zero_fit;exact(zeros_is_zero 64).
   exact(Z.ref_zero view 9817%num 10132%num Zero(V.view_nodes view 9817%num(@Eref VarOrder.T 10132%num)ltac:(member))).
Qed.
Theorem combinational_zero k:
 is_zero(Store.acc(B.reg k)(A.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(A.lane_store view))=false ->D.im_word(Store.acc 9773%num(A.lane_store view))) ->
 NE.reference_clear(A.lane_store view) ->is_zero(Store.acc 8902%num(A.lane_store view))=true ->
 k=K.MTVal ->
 is_zero(Store.acc(B.alias k)(A.lane_store view))=true /\is_zero(Store.acc(B.output k)(A.lane_store view))=true.
Proof.
 move=>Current IM NoExc Reset MtVal. subst k. cbn[B.reg B.alias B.output]in Current|-*.
   have ZWire:=Z.connection_zero view 9666%num 9665%num Current(V.view_connections view 9666%num(@Eref VarOrder.T 9665%num)ltac:(member)).
   have Z14716:=Z.ref_zero view 14716%num 9666%num ZWire(V.view_nodes view 14716%num(@Eref VarOrder.T 9666%num)ltac:(member)).
   have ZRoot:is_zero(Store.acc 14566%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 14566%num 9772%num 14717%num 14716%num ltac:(rewrite Valid;exact Z14716)(V.view_nodes view 14566%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14717%num)) (@Eref VarOrder.T (14716%num)))ltac:(member))).
     - have C14810:=NoExc Reset Valid.
       have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z14808:=ReferenceMTValNormalZero.ReferenceMTValNormalZero.normal_zero view Z14716 NoExc Reset C19917 C18992 C18066 C17133 C16207 C15276.
       have Z14717:=Z.mux_zero view 14717%num 14810%num 14809%num 14808%num ltac:(rewrite C14810;exact Z14808)(V.view_nodes view 14717%num (@Emux VarOrder.T (@Eref VarOrder.T (14810%num)) (@Eref VarOrder.T (14809%num)) (@Eref VarOrder.T (14808%num)))ltac:(member)).
       exact(Z.mux_zero view 14566%num 9772%num 14717%num 14716%num ltac:(rewrite Valid;exact Z14717)(V.view_nodes view 14566%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14717%num)) (@Eref VarOrder.T (14716%num)))ltac:(member))). }
   have ZStage:=Z.ref_zero view 10189%num 14566%num ZRoot(V.view_nodes view 10189%num(@Eref VarOrder.T 14566%num)ltac:(member)).
   have ZAlias:=Z.connection_zero view 9816%num 10189%num ZStage(V.view_connections view 9816%num(@Eref VarOrder.T 10189%num)ltac:(member)).
   have ZOut:=Z.connection_zero view 8981%num 9816%num ZAlias(V.view_connections view 8981%num(@Eref VarOrder.T 9816%num)ltac:(member)).
   exact(conj ZAlias ZOut).
Qed.
Theorem output_zero k:
 is_zero(Store.acc(B.reg k)(A.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(A.lane_store view))=false ->D.im_word(Store.acc 9773%num(A.lane_store view))) ->
 NE.reference_clear(A.lane_store view) ->is_zero(Store.acc 8902%num(A.lane_store view))=true ->
 k=K.MTVal ->
 Store.acc(B.output k)(A.lane_store view)=zeros 64.
Proof.
 move=>Current IM NoExc Reset MtVal. have[_ Zero]:=combinational_zero k Current IM NoExc Reset MtVal.
 have OutputType:TE.vtyp(B.output k)(V.view_types view)=Fuint 64.
 { apply(A.lane_type_from_frame view).
   - rewrite type_env_filter nut_segment_declarations_correct. exact(B.initial_output k).
   - exact(B.frame_output k). }
 have Alias:=A.lane_reference_connection view(B.output k)(B.alias k)64 ltac:(apply B.pending;destruct k;cbn[B.output B.alias B.statements List.In];tauto)OutputType.
 have Shape:size(Store.acc(B.output k)(A.lane_store view))= 64 by rewrite Alias P.fit_uint_low size_low.
 have Word:=is_zero_zeros Zero. by rewrite Shape in Word.
Qed.
Theorem next_zero k:
 is_zero(Store.acc(B.reg k)(A.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(A.lane_store view))=false ->D.im_word(Store.acc 9773%num(A.lane_store view))) ->
 NE.reference_clear(A.lane_store view) ->k=K.MTVal ->Store.acc(B.reg k)(C.next_registers(V.view_state view))=zeros 64.
Proof.
 move=>Current IM NoExc MtVal.
 have[word[Value Saved]]:=A.lane_driver_value view(B.reg k)64 8903%num(B.decl_prefix k)(B.decl_suffix k)(B.drive_prefix k)(B.drive_suffix k)(B.driver k)(B.decl_split k)(B.drive_split k)(B.is_reg k)(B.decl_before k)(B.decl_after k)(B.drive_after k).
 rewrite(F.invalid_free_value(B.driver k)choices phase[::](F.ConnectionBody(B.reg k))(A.lane_store view)(V.view_types view)ltac:(destruct k;reflexivity))in Value.
 injection Value as Same. rewrite -Same in Saved.
 have Zero:is_zero(C.value(B.driver k)(A.lane_store view)(V.view_types view))=true.
 { apply UIntResetReferenceMuxZero.UIntResetReferenceMuxZero.value_zero_on_clear;first exact(seed_zero k).
   move=>Reset. exact(proj1(combinational_zero k Current IM NoExc Reset MtVal)). }
 have FitZero:=W.zero_fit(Fuint 64)_ Zero.
 have Width:size(C.fit(Fuint 64)(C.value(B.driver k)(A.lane_store view)(V.view_types view)))= 64 by rewrite P.fit_uint_low size_low.
 have Result:=is_zero_zeros FitZero. rewrite Width in Result. exact(Logic.eq_trans Saved Result).
Qed.
End Actual.
End ReferenceMTValCSRZeroStep.
Print Assumptions ReferenceMTValCSRZeroStep.initial_zero.
Print Assumptions ReferenceMTValCSRZeroStep.combinational_zero.
Print Assumptions ReferenceMTValCSRZeroStep.next_zero.
