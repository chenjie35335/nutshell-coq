From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel ActualRegisterLane LoExpressionFacts.
From NutProof Require ReferenceMTrapCSRBindings ReferenceMemoryZeroWriteValues ReferenceFrontendIMCSRChoice FrontendIMInstructionDomain MisaNonCSRReferenceStep RFInitializationBase ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutProof Require IMNoExceptionExecutionDomain UIntResetReferenceMuxZero.
Module ReferenceMTrapCSRZeroStep.
Module NE:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module B:=ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.
Module K:=DUTMTrapCSRBindings.DUTMTrapCSRBindings.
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
 - have[_ Constant]:=P.node_legacy _ _ _ _ _ 10134%num _ (V.view_nodes view 10134%num(@Econst VarOrder.T(Fuint 64)(zeros 64))ltac:(member))Logic.eq_refl.
   have Zero:is_zero(Store.acc 10134%num(A.lane_store view))=true by rewrite Constant P.value_literal;apply W.zero_fit;exact(zeros_is_zero 64).
   exact(Z.ref_zero view 9821%num 10134%num Zero(V.view_nodes view 9821%num(@Eref VarOrder.T 10134%num)ltac:(member))).
 - have[_ Constant]:=P.node_legacy _ _ _ _ _ 10133%num _ (V.view_nodes view 10133%num(@Econst VarOrder.T(Fuint 64)(zeros 64))ltac:(member))Logic.eq_refl.
   have Zero:is_zero(Store.acc 10133%num(A.lane_store view))=true by rewrite Constant P.value_literal;apply W.zero_fit;exact(zeros_is_zero 64).
   exact(Z.ref_zero view 9819%num 10133%num Zero(V.view_nodes view 9819%num(@Eref VarOrder.T 10133%num)ltac:(member))).
Qed.
Theorem combinational_zero k:
 is_zero(Store.acc(B.reg k)(A.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(A.lane_store view))=false ->D.im_word(Store.acc 9773%num(A.lane_store view))) ->
 NE.reference_clear(A.lane_store view) ->is_zero(Store.acc 8902%num(A.lane_store view))=true ->
 is_zero(Store.acc(B.alias k)(A.lane_store view))=true /\is_zero(Store.acc(B.output k)(A.lane_store view))=true.
Proof.
 move=>Current IM NoExc Reset. destruct k;cbn[B.reg B.alias B.output]in Current|-*.
 - have ZWire:=Z.connection_zero view 9670%num 9669%num Current(V.view_connections view 9670%num(@Eref VarOrder.T 9669%num)ltac:(member)).
   have Z15952:=Z.ref_zero view 15952%num 9670%num ZWire(V.view_nodes view 15952%num(@Eref VarOrder.T 9670%num)ltac:(member)).
   have ZRoot:is_zero(Store.acc 20889%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 20889%num 9772%num 20890%num 15952%num ltac:(rewrite Valid;exact Z15952)(V.view_nodes view 20889%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (20890%num)) (@Eref VarOrder.T (15952%num)))ltac:(member))).
     - have C14810:=NoExc Reset Valid.
       have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z20922:=Z.mux_zero view 20922%num 19917%num 20929%num 15952%num ltac:(rewrite C19917;exact Z15952)(V.view_nodes view 20922%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (20929%num)) (@Eref VarOrder.T (15952%num)))ltac:(member)).
       have Z20915:=Z.mux_zero view 20915%num 18992%num 20923%num 20922%num ltac:(rewrite C18992;exact Z20922)(V.view_nodes view 20915%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (20923%num)) (@Eref VarOrder.T (20922%num)))ltac:(member)).
       have Z20909:=Z.mux_zero view 20909%num 18066%num 20916%num 20915%num ltac:(rewrite C18066;exact Z20915)(V.view_nodes view 20909%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (20916%num)) (@Eref VarOrder.T (20915%num)))ltac:(member)).
       have Z20902:=Z.mux_zero view 20902%num 17133%num 20910%num 20909%num ltac:(rewrite C17133;exact Z20909)(V.view_nodes view 20902%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (20910%num)) (@Eref VarOrder.T (20909%num)))ltac:(member)).
       have Z20895:=Z.mux_zero view 20895%num 16207%num 20903%num 20902%num ltac:(rewrite C16207;exact Z20902)(V.view_nodes view 20895%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (20903%num)) (@Eref VarOrder.T (20902%num)))ltac:(member)).
       have Z20891:=Z.mux_zero view 20891%num 15276%num 20896%num 20895%num ltac:(rewrite C15276;exact Z20895)(V.view_nodes view 20891%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (20896%num)) (@Eref VarOrder.T (20895%num)))ltac:(member)).
       have Z20890:=Z.mux_zero view 20890%num 14810%num 20892%num 20891%num ltac:(rewrite C14810;exact Z20891)(V.view_nodes view 20890%num (@Emux VarOrder.T (@Eref VarOrder.T (14810%num)) (@Eref VarOrder.T (20892%num)) (@Eref VarOrder.T (20891%num)))ltac:(member)).
       exact(Z.mux_zero view 20889%num 9772%num 20890%num 15952%num ltac:(rewrite Valid;exact Z20890)(V.view_nodes view 20889%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (20890%num)) (@Eref VarOrder.T (15952%num)))ltac:(member))). }
   have ZStage:=Z.ref_zero view 10191%num 20889%num ZRoot(V.view_nodes view 10191%num(@Eref VarOrder.T 20889%num)ltac:(member)).
   have ZAlias:=Z.connection_zero view 9820%num 10191%num ZStage(V.view_connections view 9820%num(@Eref VarOrder.T 10191%num)ltac:(member)).
   have ZOut:=Z.connection_zero view 8987%num 9820%num ZAlias(V.view_connections view 8987%num(@Eref VarOrder.T 9820%num)ltac:(member)).
   exact(conj ZAlias ZOut).
 - have ZWire:=Z.connection_zero view 9668%num 9667%num Current(V.view_connections view 9668%num(@Eref VarOrder.T 9667%num)ltac:(member)).
   have Z14882:=Z.ref_zero view 14882%num 9668%num ZWire(V.view_nodes view 14882%num(@Eref VarOrder.T 9668%num)ltac:(member)).
   have ZRoot:is_zero(Store.acc 14881%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 14881%num 9772%num 14883%num 14882%num ltac:(rewrite Valid;exact Z14882)(V.view_nodes view 14881%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14883%num)) (@Eref VarOrder.T (14882%num)))ltac:(member))).
     - have C14810:=NoExc Reset Valid.
       have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z19025:=Z.mux_zero view 19025%num 19917%num 19935%num 14882%num ltac:(rewrite C19917;exact Z14882)(V.view_nodes view 19025%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19935%num)) (@Eref VarOrder.T (14882%num)))ltac:(member)).
       have Z18099:=Z.mux_zero view 18099%num 18992%num 19026%num 19025%num ltac:(rewrite C18992;exact Z19025)(V.view_nodes view 18099%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (19026%num)) (@Eref VarOrder.T (19025%num)))ltac:(member)).
       have Z17166:=Z.mux_zero view 17166%num 18066%num 18100%num 18099%num ltac:(rewrite C18066;exact Z18099)(V.view_nodes view 17166%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18100%num)) (@Eref VarOrder.T (18099%num)))ltac:(member)).
       have Z16240:=Z.mux_zero view 16240%num 17133%num 17167%num 17166%num ltac:(rewrite C17133;exact Z17166)(V.view_nodes view 16240%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17167%num)) (@Eref VarOrder.T (17166%num)))ltac:(member)).
       have Z15309:=Z.mux_zero view 15309%num 16207%num 16241%num 16240%num ltac:(rewrite C16207;exact Z16240)(V.view_nodes view 15309%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16241%num)) (@Eref VarOrder.T (16240%num)))ltac:(member)).
       have Z14884:=Z.mux_zero view 14884%num 15276%num 15310%num 15309%num ltac:(rewrite C15276;exact Z15309)(V.view_nodes view 14884%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15310%num)) (@Eref VarOrder.T (15309%num)))ltac:(member)).
       have Z14883:=Z.mux_zero view 14883%num 14810%num 14885%num 14884%num ltac:(rewrite C14810;exact Z14884)(V.view_nodes view 14883%num (@Emux VarOrder.T (@Eref VarOrder.T (14810%num)) (@Eref VarOrder.T (14885%num)) (@Eref VarOrder.T (14884%num)))ltac:(member)).
       exact(Z.mux_zero view 14881%num 9772%num 14883%num 14882%num ltac:(rewrite Valid;exact Z14883)(V.view_nodes view 14881%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14883%num)) (@Eref VarOrder.T (14882%num)))ltac:(member))). }
   have ZStage:=Z.ref_zero view 10190%num 14881%num ZRoot(V.view_nodes view 10190%num(@Eref VarOrder.T 14881%num)ltac:(member)).
   have ZAlias:=Z.connection_zero view 9818%num 10190%num ZStage(V.view_connections view 9818%num(@Eref VarOrder.T 10190%num)ltac:(member)).
   have ZOut:=Z.connection_zero view 8984%num 9818%num ZAlias(V.view_connections view 8984%num(@Eref VarOrder.T 9818%num)ltac:(member)).
   exact(conj ZAlias ZOut).
Qed.
Theorem output_zero k:
 is_zero(Store.acc(B.reg k)(A.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(A.lane_store view))=false ->D.im_word(Store.acc 9773%num(A.lane_store view))) ->
 NE.reference_clear(A.lane_store view) ->is_zero(Store.acc 8902%num(A.lane_store view))=true ->
 Store.acc(B.output k)(A.lane_store view)=zeros 64.
Proof.
 move=>Current IM NoExc Reset. have[_ Zero]:=combinational_zero k Current IM NoExc Reset.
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
 NE.reference_clear(A.lane_store view) ->Store.acc(B.reg k)(C.next_registers(V.view_state view))=zeros 64.
Proof.
 move=>Current IM NoExc.
 have[word[Value Saved]]:=A.lane_driver_value view(B.reg k)64 8903%num(B.decl_prefix k)(B.decl_suffix k)(B.drive_prefix k)(B.drive_suffix k)(B.driver k)(B.decl_split k)(B.drive_split k)(B.is_reg k)(B.decl_before k)(B.decl_after k)(B.drive_after k).
 rewrite(F.invalid_free_value(B.driver k)choices phase[::](F.ConnectionBody(B.reg k))(A.lane_store view)(V.view_types view)ltac:(destruct k;reflexivity))in Value.
 injection Value as Same. rewrite -Same in Saved.
 have Zero:is_zero(C.value(B.driver k)(A.lane_store view)(V.view_types view))=true.
 { apply UIntResetReferenceMuxZero.UIntResetReferenceMuxZero.value_zero_on_clear;first exact(seed_zero k).
   move=>Reset. exact(proj1(combinational_zero k Current IM NoExc Reset)). }
 have FitZero:=W.zero_fit(Fuint 64)_ Zero.
 have Width:size(C.fit(Fuint 64)(C.value(B.driver k)(A.lane_store view)(V.view_types view)))= 64 by rewrite P.fit_uint_low size_low.
 have Result:=is_zero_zeros FitZero. rewrite Width in Result. exact(Logic.eq_trans Saved Result).
Qed.
End Actual.
End ReferenceMTrapCSRZeroStep.
Print Assumptions ReferenceMTrapCSRZeroStep.initial_zero.
Print Assumptions ReferenceMTrapCSRZeroStep.combinational_zero.
Print Assumptions ReferenceMTrapCSRZeroStep.next_zero.
