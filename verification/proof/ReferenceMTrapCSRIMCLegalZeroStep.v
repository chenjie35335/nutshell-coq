From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel ActualRegisterLane LoExpressionFacts.
From NutProof Require ReferenceMTrapCSRBindings ReferenceMemoryZeroWriteValues ReferenceFrontendIMCLegalCSRChoice FrontendIMCLegalInstructionDomain MisaNonCSRReferenceStep RFInitializationBase ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutProof Require IMCLegalNoExceptionExecutionDomain UIntResetReferenceMuxZero.
Module ReferenceMTrapCSRIMCLegalZeroStep.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.pending;cbn[ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.statements List.In];tauto.
Theorem initial_zero choices inputs states k:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 exists state,LoCircuit.LoCircuit.state_at[::]states=Some state /\Store.acc(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.reg k)(LoCircuit.LoCircuit.current_values state)=zeros 64 /\Store.acc(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.reg k)(LoCircuit.LoCircuit.next_registers state)=zeros 64.
Proof.
 move=>Run. exact(RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.reg k)64 8903%num(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_prefix k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_suffix k)(erefl _)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_split k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_after k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.pending_frame k)Run).
Qed.
Theorem first_zero choices reset_inputs initial phase inputs states(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states)k:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->Store.acc(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=>Initialize. have[state[Root[_ Next]]]:=initial_zero choices reset_inputs initial k Initialize.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.reg k)64 8903%num(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_prefix k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_suffix k)state Root(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_split k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_after k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.pending_frame k).
 by rewrite Carry Next.
Qed.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem seed_zero k:is_zero(Store.acc(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.seed k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof. destruct k;cbn[ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.seed].
 - have[_ Constant]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 10134%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10134%num(@Econst VarOrder.T(Fuint 64)(zeros 64))ltac:(member))Logic.eq_refl.
   have Zero:is_zero(Store.acc 10134%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Constant ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit;exact(zeros_is_zero 64).
   exact(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 9821%num 10134%num Zero(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 9821%num(@Eref VarOrder.T 10134%num)ltac:(member))).
 - have[_ Constant]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 10133%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10133%num(@Econst VarOrder.T(Fuint 64)(zeros 64))ltac:(member))Logic.eq_refl.
   have Zero:is_zero(Store.acc 10133%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Constant ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit;exact(zeros_is_zero 64).
   exact(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 9819%num 10133%num Zero(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 9819%num(@Eref VarOrder.T 10133%num)ltac:(member))).
Qed.
Theorem combinational_zero k:
 is_zero(Store.acc(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.reference_clear(ActualRegisterLane.ActualRegisterLane.lane_store view) ->is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.alias k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\is_zero(Store.acc(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.output k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Current IM NoExc Reset. destruct k;cbn[ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.reg ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.alias ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.output]in Current|-*.
 - have ZWire:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 9670%num 9669%num Current(ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 9670%num(@Eref VarOrder.T 9669%num)ltac:(member)).
   have Z15952:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 15952%num 9670%num ZWire(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 15952%num(@Eref VarOrder.T 9670%num)ltac:(member)).
   have ZRoot:is_zero(Store.acc 20889%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
     - exact(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 20889%num 9772%num 20890%num 15952%num ltac:(rewrite Valid;exact Z15952)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 20889%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (20890%num)) (@Eref VarOrder.T (15952%num)))ltac:(member))).
     - have C14810:=NoExc Reset Valid.
       have Clear:=ReferenceFrontendIMCLegalCSRChoice.ReferenceFrontendIMCLegalCSRChoice.decoded_no_csr view(ReferenceFrontendIMCLegalCSRChoice.ReferenceFrontendIMCLegalCSRChoice.decoded_imc view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z20922:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 20922%num 19917%num 20929%num 15952%num ltac:(rewrite C19917;exact Z15952)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 20922%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (20929%num)) (@Eref VarOrder.T (15952%num)))ltac:(member)).
       have Z20915:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 20915%num 18992%num 20923%num 20922%num ltac:(rewrite C18992;exact Z20922)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 20915%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (20923%num)) (@Eref VarOrder.T (20922%num)))ltac:(member)).
       have Z20909:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 20909%num 18066%num 20916%num 20915%num ltac:(rewrite C18066;exact Z20915)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 20909%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (20916%num)) (@Eref VarOrder.T (20915%num)))ltac:(member)).
       have Z20902:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 20902%num 17133%num 20910%num 20909%num ltac:(rewrite C17133;exact Z20909)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 20902%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (20910%num)) (@Eref VarOrder.T (20909%num)))ltac:(member)).
       have Z20895:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 20895%num 16207%num 20903%num 20902%num ltac:(rewrite C16207;exact Z20902)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 20895%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (20903%num)) (@Eref VarOrder.T (20902%num)))ltac:(member)).
       have Z20891:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 20891%num 15276%num 20896%num 20895%num ltac:(rewrite C15276;exact Z20895)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 20891%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (20896%num)) (@Eref VarOrder.T (20895%num)))ltac:(member)).
       have Z20890:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 20890%num 14810%num 20892%num 20891%num ltac:(rewrite C14810;exact Z20891)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 20890%num (@Emux VarOrder.T (@Eref VarOrder.T (14810%num)) (@Eref VarOrder.T (20892%num)) (@Eref VarOrder.T (20891%num)))ltac:(member)).
       exact(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 20889%num 9772%num 20890%num 15952%num ltac:(rewrite Valid;exact Z20890)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 20889%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (20890%num)) (@Eref VarOrder.T (15952%num)))ltac:(member))). }
   have ZStage:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 10191%num 20889%num ZRoot(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10191%num(@Eref VarOrder.T 20889%num)ltac:(member)).
   have ZAlias:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 9820%num 10191%num ZStage(ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 9820%num(@Eref VarOrder.T 10191%num)ltac:(member)).
   have ZOut:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8987%num 9820%num ZAlias(ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8987%num(@Eref VarOrder.T 9820%num)ltac:(member)).
   exact(conj ZAlias ZOut).
 - have ZWire:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 9668%num 9667%num Current(ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 9668%num(@Eref VarOrder.T 9667%num)ltac:(member)).
   have Z14882:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 14882%num 9668%num ZWire(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14882%num(@Eref VarOrder.T 9668%num)ltac:(member)).
   have ZRoot:is_zero(Store.acc 14881%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
     - exact(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 14881%num 9772%num 14883%num 14882%num ltac:(rewrite Valid;exact Z14882)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14881%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14883%num)) (@Eref VarOrder.T (14882%num)))ltac:(member))).
     - have C14810:=NoExc Reset Valid.
       have Clear:=ReferenceFrontendIMCLegalCSRChoice.ReferenceFrontendIMCLegalCSRChoice.decoded_no_csr view(ReferenceFrontendIMCLegalCSRChoice.ReferenceFrontendIMCLegalCSRChoice.decoded_imc view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z19025:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 19025%num 19917%num 19935%num 14882%num ltac:(rewrite C19917;exact Z14882)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 19025%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19935%num)) (@Eref VarOrder.T (14882%num)))ltac:(member)).
       have Z18099:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 18099%num 18992%num 19026%num 19025%num ltac:(rewrite C18992;exact Z19025)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 18099%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (19026%num)) (@Eref VarOrder.T (19025%num)))ltac:(member)).
       have Z17166:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 17166%num 18066%num 18100%num 18099%num ltac:(rewrite C18066;exact Z18099)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 17166%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18100%num)) (@Eref VarOrder.T (18099%num)))ltac:(member)).
       have Z16240:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 16240%num 17133%num 17167%num 17166%num ltac:(rewrite C17133;exact Z17166)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 16240%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17167%num)) (@Eref VarOrder.T (17166%num)))ltac:(member)).
       have Z15309:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 15309%num 16207%num 16241%num 16240%num ltac:(rewrite C16207;exact Z16240)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 15309%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16241%num)) (@Eref VarOrder.T (16240%num)))ltac:(member)).
       have Z14884:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 14884%num 15276%num 15310%num 15309%num ltac:(rewrite C15276;exact Z15309)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14884%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15310%num)) (@Eref VarOrder.T (15309%num)))ltac:(member)).
       have Z14883:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 14883%num 14810%num 14885%num 14884%num ltac:(rewrite C14810;exact Z14884)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14883%num (@Emux VarOrder.T (@Eref VarOrder.T (14810%num)) (@Eref VarOrder.T (14885%num)) (@Eref VarOrder.T (14884%num)))ltac:(member)).
       exact(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 14881%num 9772%num 14883%num 14882%num ltac:(rewrite Valid;exact Z14883)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14881%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14883%num)) (@Eref VarOrder.T (14882%num)))ltac:(member))). }
   have ZStage:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 10190%num 14881%num ZRoot(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10190%num(@Eref VarOrder.T 14881%num)ltac:(member)).
   have ZAlias:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 9818%num 10190%num ZStage(ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 9818%num(@Eref VarOrder.T 10190%num)ltac:(member)).
   have ZOut:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8984%num 9818%num ZAlias(ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8984%num(@Eref VarOrder.T 9818%num)ltac:(member)).
   exact(conj ZAlias ZOut).
Qed.
Theorem output_zero k:
 is_zero(Store.acc(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.reference_clear(ActualRegisterLane.ActualRegisterLane.lane_store view) ->is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.output k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=>Current IM NoExc Reset. have[_ Zero]:=combinational_zero k Current IM NoExc Reset.
 have OutputType:TE.vtyp(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.output k)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 { apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
   - rewrite type_env_filter nut_segment_declarations_correct. exact(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.initial_output k).
   - exact(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.frame_output k). }
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.output k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.alias k)64 ltac:(apply ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.pending;destruct k;cbn[ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.output ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.alias ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.statements List.In];tauto)OutputType.
 have Shape:size(Store.acc(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.output k)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 64 by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Word:=is_zero_zeros Zero. by rewrite Shape in Word.
Qed.
Theorem next_zero k:
 is_zero(Store.acc(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.reference_clear(ActualRegisterLane.ActualRegisterLane.lane_store view) ->Store.acc(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.reg k)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 64.
Proof.
 move=>Current IM NoExc.
 have[word[Value Saved]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.reg k)64 8903%num(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_prefix k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_suffix k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.drive_prefix k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.drive_suffix k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.driver k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_split k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.drive_split k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.is_reg k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_before k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_after k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.drive_after k).
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.driver k)choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.reg k))(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)ltac:(destruct k;reflexivity))in Value.
 injection Value as Same. rewrite -Same in Saved.
 have Zero:is_zero(LoCircuit.LoCircuit.value(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.driver k)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))=true.
 { apply UIntResetReferenceMuxZero.UIntResetReferenceMuxZero.value_zero_on_clear;first exact(seed_zero k).
   move=>Reset. exact(proj1(combinational_zero k Current IM NoExc Reset)). }
 have FitZero:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit(Fuint 64)_ Zero.
 have Width:size(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.value(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.driver k)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)))= 64 by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Result:=is_zero_zeros FitZero. rewrite Width in Result. exact(Logic.eq_trans Saved Result).
Qed.
End Actual.
End ReferenceMTrapCSRIMCLegalZeroStep.


