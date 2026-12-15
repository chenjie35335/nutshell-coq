From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel ActualRegisterLane LoExpressionFacts.
From NutProof Require ReferenceTValCSRBindings ReferenceMemoryZeroWriteValues ReferenceFrontendIMCLegalCSRChoice FrontendIMCLegalInstructionDomain MisaNonCSRReferenceStep RFInitializationBase ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutProof Require IMCLegalNoExceptionExecutionDomain UIntResetReferenceMuxZero.
Module ReferenceSTValCSRIMCLegalZeroStep.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply ReferenceTValCSRBindings.ReferenceTValCSRBindings.pending;cbn[ReferenceTValCSRBindings.ReferenceTValCSRBindings.statements List.In];tauto.
Theorem initial_zero choices inputs states k:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 exists state,LoCircuit.LoCircuit.state_at[::]states=Some state /\Store.acc(ReferenceTValCSRBindings.ReferenceTValCSRBindings.reg k)(LoCircuit.LoCircuit.current_values state)=zeros 64 /\Store.acc(ReferenceTValCSRBindings.ReferenceTValCSRBindings.reg k)(LoCircuit.LoCircuit.next_registers state)=zeros 64.
Proof.
 move=>Run. exact(RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts(ReferenceTValCSRBindings.ReferenceTValCSRBindings.reg k)64 8903%num(ReferenceTValCSRBindings.ReferenceTValCSRBindings.decl_prefix k)(ReferenceTValCSRBindings.ReferenceTValCSRBindings.decl_suffix k)(erefl _)(ReferenceTValCSRBindings.ReferenceTValCSRBindings.decl_split k)(ReferenceTValCSRBindings.ReferenceTValCSRBindings.decl_after k)(ReferenceTValCSRBindings.ReferenceTValCSRBindings.pending_frame k)Run).
Qed.
Theorem first_zero choices reset_inputs initial phase inputs states(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states)k:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->Store.acc(ReferenceTValCSRBindings.ReferenceTValCSRBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=>Initialize. have[state[Root[_ Next]]]:=initial_zero choices reset_inputs initial k Initialize.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view(ReferenceTValCSRBindings.ReferenceTValCSRBindings.reg k)64 8903%num(ReferenceTValCSRBindings.ReferenceTValCSRBindings.decl_prefix k)(ReferenceTValCSRBindings.ReferenceTValCSRBindings.decl_suffix k)state Root(ReferenceTValCSRBindings.ReferenceTValCSRBindings.decl_split k)(ReferenceTValCSRBindings.ReferenceTValCSRBindings.decl_after k)(ReferenceTValCSRBindings.ReferenceTValCSRBindings.pending_frame k).
 by rewrite Carry Next.
Qed.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem seed_zero k:is_zero(Store.acc(ReferenceTValCSRBindings.ReferenceTValCSRBindings.seed k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof. destruct k;cbn[ReferenceTValCSRBindings.ReferenceTValCSRBindings.seed].
 - have[_ Constant]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 10126%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10126%num(@Econst VarOrder.T(Fuint 64)(zeros 64))ltac:(member))Logic.eq_refl.
   have Zero:is_zero(Store.acc 10126%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Constant ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit;exact(zeros_is_zero 64).
   exact(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 9805%num 10126%num Zero(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 9805%num(@Eref VarOrder.T 10126%num)ltac:(member))).
 - have[_ Constant]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 10132%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10132%num(@Econst VarOrder.T(Fuint 64)(zeros 64))ltac:(member))Logic.eq_refl.
   have Zero:is_zero(Store.acc 10132%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Constant ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit;exact(zeros_is_zero 64).
   exact(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 9817%num 10132%num Zero(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 9817%num(@Eref VarOrder.T 10132%num)ltac:(member))).
Qed.
Theorem combinational_zero k:
 is_zero(Store.acc(ReferenceTValCSRBindings.ReferenceTValCSRBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.reference_clear(ActualRegisterLane.ActualRegisterLane.lane_store view) ->is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 k=DUTTValCSRBindings.DUTTValCSRBindings.STVal ->
 is_zero(Store.acc(ReferenceTValCSRBindings.ReferenceTValCSRBindings.alias k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\is_zero(Store.acc(ReferenceTValCSRBindings.ReferenceTValCSRBindings.output k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Current IM NoExc Reset StVal. subst k. cbn[ReferenceTValCSRBindings.ReferenceTValCSRBindings.reg ReferenceTValCSRBindings.ReferenceTValCSRBindings.alias ReferenceTValCSRBindings.ReferenceTValCSRBindings.output]in Current|-*.
   have ZWire:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 9654%num 9653%num Current(ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 9654%num(@Eref VarOrder.T 9653%num)ltac:(member)).
   have Z14642:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 14642%num 9654%num ZWire(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14642%num(@Eref VarOrder.T 9654%num)ltac:(member)).
   have ZRoot:is_zero(Store.acc 14562%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
     - exact(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 14562%num 9772%num 14643%num 14642%num ltac:(rewrite Valid;exact Z14642)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14562%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14643%num)) (@Eref VarOrder.T (14642%num)))ltac:(member))).
     - have C14810:=NoExc Reset Valid.
       have Clear:=ReferenceFrontendIMCLegalCSRChoice.ReferenceFrontendIMCLegalCSRChoice.decoded_no_csr view(ReferenceFrontendIMCLegalCSRChoice.ReferenceFrontendIMCLegalCSRChoice.decoded_imc view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z19011:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 19011%num 19917%num 19927%num 14642%num ltac:(rewrite C19917;exact Z14642)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 19011%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19927%num)) (@Eref VarOrder.T (14642%num)))ltac:(member)).
       have Z18085:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 18085%num 18992%num 19012%num 19011%num ltac:(rewrite C18992;exact Z19011)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 18085%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (19012%num)) (@Eref VarOrder.T (19011%num)))ltac:(member)).
       have Z17152:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 17152%num 18066%num 18086%num 18085%num ltac:(rewrite C18066;exact Z18085)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 17152%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18086%num)) (@Eref VarOrder.T (18085%num)))ltac:(member)).
       have Z16226:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 16226%num 17133%num 17153%num 17152%num ltac:(rewrite C17133;exact Z17152)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 16226%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17153%num)) (@Eref VarOrder.T (17152%num)))ltac:(member)).
       have Z15295:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 15295%num 16207%num 16227%num 16226%num ltac:(rewrite C16207;exact Z16226)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 15295%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16227%num)) (@Eref VarOrder.T (16226%num)))ltac:(member)).
       have Z14815:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 14815%num 15276%num 15296%num 15295%num ltac:(rewrite C15276;exact Z15295)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14815%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15296%num)) (@Eref VarOrder.T (15295%num)))ltac:(member)).
       have Z14643:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 14643%num 14810%num 14816%num 14815%num ltac:(rewrite C14810;exact Z14815)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14643%num (@Emux VarOrder.T (@Eref VarOrder.T (14810%num)) (@Eref VarOrder.T (14816%num)) (@Eref VarOrder.T (14815%num)))ltac:(member)).
       exact(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 14562%num 9772%num 14643%num 14642%num ltac:(rewrite Valid;exact Z14643)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14562%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14643%num)) (@Eref VarOrder.T (14642%num)))ltac:(member))). }
   have ZStage:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 10183%num 14562%num ZRoot(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10183%num(@Eref VarOrder.T 14562%num)ltac:(member)).
   have ZAlias:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 9804%num 10183%num ZStage(ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 9804%num(@Eref VarOrder.T 10183%num)ltac:(member)).
   have ZOut:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8960%num 9804%num ZAlias(ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8960%num(@Eref VarOrder.T 9804%num)ltac:(member)).
   exact(conj ZAlias ZOut).
Qed.
Theorem output_zero k:
 is_zero(Store.acc(ReferenceTValCSRBindings.ReferenceTValCSRBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.reference_clear(ActualRegisterLane.ActualRegisterLane.lane_store view) ->is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 k=DUTTValCSRBindings.DUTTValCSRBindings.STVal ->
 Store.acc(ReferenceTValCSRBindings.ReferenceTValCSRBindings.output k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=>Current IM NoExc Reset StVal. have[_ Zero]:=combinational_zero k Current IM NoExc Reset StVal.
 have OutputType:TE.vtyp(ReferenceTValCSRBindings.ReferenceTValCSRBindings.output k)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 { apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
   - rewrite type_env_filter nut_segment_declarations_correct. exact(ReferenceTValCSRBindings.ReferenceTValCSRBindings.initial_output k).
   - exact(ReferenceTValCSRBindings.ReferenceTValCSRBindings.frame_output k). }
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view(ReferenceTValCSRBindings.ReferenceTValCSRBindings.output k)(ReferenceTValCSRBindings.ReferenceTValCSRBindings.alias k)64 ltac:(apply ReferenceTValCSRBindings.ReferenceTValCSRBindings.pending;destruct k;cbn[ReferenceTValCSRBindings.ReferenceTValCSRBindings.output ReferenceTValCSRBindings.ReferenceTValCSRBindings.alias ReferenceTValCSRBindings.ReferenceTValCSRBindings.statements List.In];tauto)OutputType.
 have Shape:size(Store.acc(ReferenceTValCSRBindings.ReferenceTValCSRBindings.output k)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 64 by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Word:=is_zero_zeros Zero. by rewrite Shape in Word.
Qed.
Theorem next_zero k:
 is_zero(Store.acc(ReferenceTValCSRBindings.ReferenceTValCSRBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.reference_clear(ActualRegisterLane.ActualRegisterLane.lane_store view) ->k=DUTTValCSRBindings.DUTTValCSRBindings.STVal ->Store.acc(ReferenceTValCSRBindings.ReferenceTValCSRBindings.reg k)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 64.
Proof.
 move=>Current IM NoExc StVal.
 have[word[Value Saved]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view(ReferenceTValCSRBindings.ReferenceTValCSRBindings.reg k)64 8903%num(ReferenceTValCSRBindings.ReferenceTValCSRBindings.decl_prefix k)(ReferenceTValCSRBindings.ReferenceTValCSRBindings.decl_suffix k)(ReferenceTValCSRBindings.ReferenceTValCSRBindings.drive_prefix k)(ReferenceTValCSRBindings.ReferenceTValCSRBindings.drive_suffix k)(ReferenceTValCSRBindings.ReferenceTValCSRBindings.driver k)(ReferenceTValCSRBindings.ReferenceTValCSRBindings.decl_split k)(ReferenceTValCSRBindings.ReferenceTValCSRBindings.drive_split k)(ReferenceTValCSRBindings.ReferenceTValCSRBindings.is_reg k)(ReferenceTValCSRBindings.ReferenceTValCSRBindings.decl_before k)(ReferenceTValCSRBindings.ReferenceTValCSRBindings.decl_after k)(ReferenceTValCSRBindings.ReferenceTValCSRBindings.drive_after k).
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(ReferenceTValCSRBindings.ReferenceTValCSRBindings.driver k)choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody(ReferenceTValCSRBindings.ReferenceTValCSRBindings.reg k))(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)ltac:(destruct k;reflexivity))in Value.
 injection Value as Same. rewrite -Same in Saved.
 have Zero:is_zero(LoCircuit.LoCircuit.value(ReferenceTValCSRBindings.ReferenceTValCSRBindings.driver k)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))=true.
 { apply UIntResetReferenceMuxZero.UIntResetReferenceMuxZero.value_zero_on_clear;first exact(seed_zero k).
   move=>Reset. exact(proj1(combinational_zero k Current IM NoExc Reset StVal)). }
 have FitZero:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit(Fuint 64)_ Zero.
 have Width:size(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.value(ReferenceTValCSRBindings.ReferenceTValCSRBindings.driver k)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)))= 64 by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Result:=is_zero_zeros FitZero. rewrite Width in Result. exact(Logic.eq_trans Saved Result).
Qed.
End Actual.
End ReferenceSTValCSRIMCLegalZeroStep.


