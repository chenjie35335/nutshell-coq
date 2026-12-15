From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel ActualRegisterLane LoExpressionFacts.
From NutProof Require ReferenceMipCSRBindings ReferenceMemoryZeroWriteValues ReferenceFrontendIMCLegalCSRChoice FrontendIMCLegalInstructionDomain MisaNonCSRReferenceStep RFInitializationBase ParameterizedRFTransitionCone MscratchWriteOwnerZero.
Module ReferenceMipCSRIMCLegalZeroStep.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply ReferenceMipCSRBindings.ReferenceMipCSRBindings.pending;cbn[ReferenceMipCSRBindings.ReferenceMipCSRBindings.statements List.In];tauto.
Theorem initial_zero choices inputs states k:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 exists state,LoCircuit.LoCircuit.state_at[::]states=Some state /\Store.acc(ReferenceMipCSRBindings.ReferenceMipCSRBindings.reg k)(LoCircuit.LoCircuit.current_values state)=zeros 64 /\Store.acc(ReferenceMipCSRBindings.ReferenceMipCSRBindings.reg k)(LoCircuit.LoCircuit.next_registers state)=zeros 64.
Proof.
 move=>Run. exact(RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts(ReferenceMipCSRBindings.ReferenceMipCSRBindings.reg k)64 8903%num(ReferenceMipCSRBindings.ReferenceMipCSRBindings.decl_prefix k)(ReferenceMipCSRBindings.ReferenceMipCSRBindings.decl_suffix k)(erefl _)(ReferenceMipCSRBindings.ReferenceMipCSRBindings.decl_split k)(ReferenceMipCSRBindings.ReferenceMipCSRBindings.decl_after k)(ReferenceMipCSRBindings.ReferenceMipCSRBindings.pending_frame k)Run).
Qed.
Theorem first_zero choices reset_inputs initial phase inputs states(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states)k:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->Store.acc(ReferenceMipCSRBindings.ReferenceMipCSRBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=>Initialize. have[state[Root[_ Next]]]:=initial_zero choices reset_inputs initial k Initialize.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view(ReferenceMipCSRBindings.ReferenceMipCSRBindings.reg k)64 8903%num(ReferenceMipCSRBindings.ReferenceMipCSRBindings.decl_prefix k)(ReferenceMipCSRBindings.ReferenceMipCSRBindings.decl_suffix k)state Root(ReferenceMipCSRBindings.ReferenceMipCSRBindings.decl_split k)(ReferenceMipCSRBindings.ReferenceMipCSRBindings.decl_after k)(ReferenceMipCSRBindings.ReferenceMipCSRBindings.pending_frame k).
 by rewrite Carry Next.
Qed.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem combinational_zero k:
 is_zero(Store.acc(ReferenceMipCSRBindings.ReferenceMipCSRBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 is_zero(Store.acc(ReferenceMipCSRBindings.ReferenceMipCSRBindings.alias k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\is_zero(Store.acc(ReferenceMipCSRBindings.ReferenceMipCSRBindings.output k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\is_zero(Store.acc(ReferenceMipCSRBindings.ReferenceMipCSRBindings.seed k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Current IM. destruct k;cbn[ReferenceMipCSRBindings.ReferenceMipCSRBindings.reg ReferenceMipCSRBindings.ReferenceMipCSRBindings.alias ReferenceMipCSRBindings.ReferenceMipCSRBindings.output ReferenceMipCSRBindings.ReferenceMipCSRBindings.seed]in Current|-*.
 - have ZWire:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 9674%num 9673%num Current (ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 9674%num (@Eref VarOrder.T (9673%num)) ltac:(member)).
   have ZOld:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 14654%num 9674%num ZWire (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14654%num (@Eref VarOrder.T (9674%num)) ltac:(member)).
   have ZRoot:is_zero(Store.acc 14568%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
     - exact(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 14568%num 9772%num 14655%num 14654%num ltac:(rewrite Valid;exact ZOld)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14568%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14655%num)) (@Eref VarOrder.T (14654%num))) ltac:(member))).
     - have Clear:=ReferenceFrontendIMCLegalCSRChoice.ReferenceFrontendIMCLegalCSRChoice.decoded_no_csr view(ReferenceFrontendIMCLegalCSRChoice.ReferenceFrontendIMCLegalCSRChoice.decoded_imc view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z19029:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 19029%num 19917%num 19937%num 14654%num ltac:(rewrite C19917;exact ZOld)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 19029%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19937%num)) (@Eref VarOrder.T (14654%num))) ltac:(member)).
       have Z18103:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 18103%num 18992%num 19030%num 19029%num ltac:(rewrite C18992;exact Z19029)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 18103%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (19030%num)) (@Eref VarOrder.T (19029%num))) ltac:(member)).
       have Z17170:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 17170%num 18066%num 18104%num 18103%num ltac:(rewrite C18066;exact Z18103)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 17170%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18104%num)) (@Eref VarOrder.T (18103%num))) ltac:(member)).
       have Z16244:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 16244%num 17133%num 17171%num 17170%num ltac:(rewrite C17133;exact Z17170)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 16244%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17171%num)) (@Eref VarOrder.T (17170%num))) ltac:(member)).
       have Z15313:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 15313%num 16207%num 16245%num 16244%num ltac:(rewrite C16207;exact Z16244)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 15313%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16245%num)) (@Eref VarOrder.T (16244%num))) ltac:(member)).
       have Z14655:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 14655%num 15276%num 15314%num 15313%num ltac:(rewrite C15276;exact Z15313)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14655%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15314%num)) (@Eref VarOrder.T (15313%num))) ltac:(member)).
       exact(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 14568%num 9772%num 14655%num 14654%num ltac:(rewrite Valid;exact Z14655)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14568%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14655%num)) (@Eref VarOrder.T (14654%num))) ltac:(member))). }
   have ZStage:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 10193%num 14568%num ZRoot (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10193%num (@Eref VarOrder.T (14568%num)) ltac:(member)).
   have ZAlias:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 9824%num 10193%num ZStage (ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 9824%num (@Eref VarOrder.T (10193%num)) ltac:(member)).
   have ZOut:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8951%num 9824%num ZAlias (ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8951%num (@Eref VarOrder.T (9824%num)) ltac:(member)).
   have[_ Constant]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 10136%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10136%num (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(member))(erefl true).
   have ZConst:is_zero(Store.acc 10136%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { rewrite Constant ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. exact(zeros_is_zero 64). }
   have ZSeed:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 9825%num 10136%num ZConst (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 9825%num (@Eref VarOrder.T (10136%num)) ltac:(member)).
   exact(conj ZAlias(conj ZOut ZSeed)).
Qed.
Theorem output_zero k:
 is_zero(Store.acc(ReferenceMipCSRBindings.ReferenceMipCSRBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 Store.acc(ReferenceMipCSRBindings.ReferenceMipCSRBindings.output k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=>Current IM. have[_[Zero _]]:=combinational_zero k Current IM.
 have OutputType:TE.vtyp(ReferenceMipCSRBindings.ReferenceMipCSRBindings.output k)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 { apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
   - rewrite type_env_filter nut_segment_declarations_correct. exact(ReferenceMipCSRBindings.ReferenceMipCSRBindings.initial_output k).
   - exact(ReferenceMipCSRBindings.ReferenceMipCSRBindings.frame_output k). }
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view(ReferenceMipCSRBindings.ReferenceMipCSRBindings.output k)(ReferenceMipCSRBindings.ReferenceMipCSRBindings.alias k)64 ltac:(apply ReferenceMipCSRBindings.ReferenceMipCSRBindings.pending;destruct k;cbn[ReferenceMipCSRBindings.ReferenceMipCSRBindings.output ReferenceMipCSRBindings.ReferenceMipCSRBindings.alias ReferenceMipCSRBindings.ReferenceMipCSRBindings.statements List.In];tauto)OutputType.
 have Shape:size(Store.acc(ReferenceMipCSRBindings.ReferenceMipCSRBindings.output k)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 64 by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Word:=is_zero_zeros Zero. by rewrite Shape in Word.
Qed.
Theorem next_zero k:
 is_zero(Store.acc(ReferenceMipCSRBindings.ReferenceMipCSRBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 Store.acc(ReferenceMipCSRBindings.ReferenceMipCSRBindings.reg k)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 64.
Proof.
 move=>Current IM. have[Alias[_ Seed]]:=combinational_zero k Current IM.
 have[word[Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view(ReferenceMipCSRBindings.ReferenceMipCSRBindings.reg k)64 8903%num(ReferenceMipCSRBindings.ReferenceMipCSRBindings.decl_prefix k)(ReferenceMipCSRBindings.ReferenceMipCSRBindings.decl_suffix k)(ReferenceMipCSRBindings.ReferenceMipCSRBindings.drive_prefix k)(ReferenceMipCSRBindings.ReferenceMipCSRBindings.drive_suffix k)(ReferenceMipCSRBindings.ReferenceMipCSRBindings.driver k)(ReferenceMipCSRBindings.ReferenceMipCSRBindings.decl_split k)(ReferenceMipCSRBindings.ReferenceMipCSRBindings.drive_split k)(ReferenceMipCSRBindings.ReferenceMipCSRBindings.is_reg k)(ReferenceMipCSRBindings.ReferenceMipCSRBindings.decl_before k)(ReferenceMipCSRBindings.ReferenceMipCSRBindings.decl_after k)(ReferenceMipCSRBindings.ReferenceMipCSRBindings.drive_after k).
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(ReferenceMipCSRBindings.ReferenceMipCSRBindings.driver k)choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody(ReferenceMipCSRBindings.ReferenceMipCSRBindings.reg k))(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)ltac:(destruct k;reflexivity))in Value.
 have Same:=Some_inj Value. rewrite -Same in Next.
 have Zero:is_zero(LoCircuit.LoCircuit.value(ReferenceMipCSRBindings.ReferenceMipCSRBindings.driver k)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))=true.
 { unfold ReferenceMipCSRBindings.ReferenceMipCSRBindings.driver. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref. cbn[LoFirrtl.type_of_fexpr].
   destruct(TE.vtyp(ReferenceMipCSRBindings.ReferenceMipCSRBindings.seed k)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view));destruct(TE.vtyp(ReferenceMipCSRBindings.ReferenceMipCSRBindings.alias k)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view));try reflexivity;
   case:(is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));
   first[exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ Alias)|exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext _ _ Alias)|exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ Seed)|exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext _ _ Seed)]. }
 have FitZero:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit(Fuint 64)_ Zero.
 have Shape:size(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.value(ReferenceMipCSRBindings.ReferenceMipCSRBindings.driver k)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)))= 64 by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Word:=is_zero_zeros FitZero. rewrite Shape in Word. exact(Logic.eq_trans Next Word).
Qed.
End Actual.
End ReferenceMipCSRIMCLegalZeroStep.


