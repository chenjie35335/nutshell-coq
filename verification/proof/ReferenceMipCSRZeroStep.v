From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel ActualRegisterLane LoExpressionFacts.
From NutProof Require ReferenceMipCSRBindings ReferenceMemoryZeroWriteValues ReferenceFrontendIMCSRChoice FrontendIMInstructionDomain MisaNonCSRReferenceStep RFInitializationBase ParameterizedRFTransitionCone MscratchWriteOwnerZero.
Module ReferenceMipCSRZeroStep.
Module B:=ReferenceMipCSRBindings.ReferenceMipCSRBindings.
Module K:=B.K.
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
Theorem combinational_zero k:
 is_zero(Store.acc(B.reg k)(A.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(A.lane_store view))=false ->D.im_word(Store.acc 9773%num(A.lane_store view))) ->
 is_zero(Store.acc(B.alias k)(A.lane_store view))=true /\is_zero(Store.acc(B.output k)(A.lane_store view))=true /\is_zero(Store.acc(B.seed k)(A.lane_store view))=true.
Proof.
 move=>Current IM. destruct k;cbn[B.reg B.alias B.output B.seed]in Current|-*.
 - have ZWire:=Z.connection_zero view 9674%num 9673%num Current (V.view_connections view 9674%num (@Eref VarOrder.T (9673%num)) ltac:(member)).
   have ZOld:=Z.ref_zero view 14654%num 9674%num ZWire (V.view_nodes view 14654%num (@Eref VarOrder.T (9674%num)) ltac:(member)).
   have ZRoot:is_zero(Store.acc 14568%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 14568%num 9772%num 14655%num 14654%num ltac:(rewrite Valid;exact ZOld)(V.view_nodes view 14568%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14655%num)) (@Eref VarOrder.T (14654%num))) ltac:(member))).
     - have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z19029:=Z.mux_zero view 19029%num 19917%num 19937%num 14654%num ltac:(rewrite C19917;exact ZOld)(V.view_nodes view 19029%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19937%num)) (@Eref VarOrder.T (14654%num))) ltac:(member)).
       have Z18103:=Z.mux_zero view 18103%num 18992%num 19030%num 19029%num ltac:(rewrite C18992;exact Z19029)(V.view_nodes view 18103%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (19030%num)) (@Eref VarOrder.T (19029%num))) ltac:(member)).
       have Z17170:=Z.mux_zero view 17170%num 18066%num 18104%num 18103%num ltac:(rewrite C18066;exact Z18103)(V.view_nodes view 17170%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18104%num)) (@Eref VarOrder.T (18103%num))) ltac:(member)).
       have Z16244:=Z.mux_zero view 16244%num 17133%num 17171%num 17170%num ltac:(rewrite C17133;exact Z17170)(V.view_nodes view 16244%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17171%num)) (@Eref VarOrder.T (17170%num))) ltac:(member)).
       have Z15313:=Z.mux_zero view 15313%num 16207%num 16245%num 16244%num ltac:(rewrite C16207;exact Z16244)(V.view_nodes view 15313%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16245%num)) (@Eref VarOrder.T (16244%num))) ltac:(member)).
       have Z14655:=Z.mux_zero view 14655%num 15276%num 15314%num 15313%num ltac:(rewrite C15276;exact Z15313)(V.view_nodes view 14655%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15314%num)) (@Eref VarOrder.T (15313%num))) ltac:(member)).
       exact(Z.mux_zero view 14568%num 9772%num 14655%num 14654%num ltac:(rewrite Valid;exact Z14655)(V.view_nodes view 14568%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14655%num)) (@Eref VarOrder.T (14654%num))) ltac:(member))). }
   have ZStage:=Z.ref_zero view 10193%num 14568%num ZRoot (V.view_nodes view 10193%num (@Eref VarOrder.T (14568%num)) ltac:(member)).
   have ZAlias:=Z.connection_zero view 9824%num 10193%num ZStage (V.view_connections view 9824%num (@Eref VarOrder.T (10193%num)) ltac:(member)).
   have ZOut:=Z.connection_zero view 8951%num 9824%num ZAlias (V.view_connections view 8951%num (@Eref VarOrder.T (9824%num)) ltac:(member)).
   have[_ Constant]:=P.node_legacy choices phase[::]_ _ 10136%num _ (V.view_nodes view 10136%num (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(member))(erefl true).
   have ZConst:is_zero(Store.acc 10136%num(A.lane_store view))=true.
   { rewrite Constant P.value_literal. apply W.zero_fit. exact(zeros_is_zero 64). }
   have ZSeed:=Z.ref_zero view 9825%num 10136%num ZConst (V.view_nodes view 9825%num (@Eref VarOrder.T (10136%num)) ltac:(member)).
   exact(conj ZAlias(conj ZOut ZSeed)).
Qed.
Theorem output_zero k:
 is_zero(Store.acc(B.reg k)(A.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(A.lane_store view))=false ->D.im_word(Store.acc 9773%num(A.lane_store view))) ->
 Store.acc(B.output k)(A.lane_store view)=zeros 64.
Proof.
 move=>Current IM. have[_[Zero _]]:=combinational_zero k Current IM.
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
 Store.acc(B.reg k)(C.next_registers(V.view_state view))=zeros 64.
Proof.
 move=>Current IM. have[Alias[_ Seed]]:=combinational_zero k Current IM.
 have[word[Value Next]]:=A.lane_driver_value view(B.reg k)64 8903%num(B.decl_prefix k)(B.decl_suffix k)(B.drive_prefix k)(B.drive_suffix k)(B.driver k)(B.decl_split k)(B.drive_split k)(B.is_reg k)(B.decl_before k)(B.decl_after k)(B.drive_after k).
 rewrite(F.invalid_free_value(B.driver k)choices phase[::](F.ConnectionBody(B.reg k))(A.lane_store view)(V.view_types view)ltac:(destruct k;reflexivity))in Value.
 have Same:=Some_inj Value. rewrite -Same in Next.
 have Zero:is_zero(C.value(B.driver k)(A.lane_store view)(V.view_types view))=true.
 { unfold B.driver. rewrite P.value_mux !P.value_ref. cbn[LoFirrtl.type_of_fexpr].
   destruct(TE.vtyp(B.seed k)(V.view_types view));destruct(TE.vtyp(B.alias k)(V.view_types view));try reflexivity;
   case:(is_zero(Store.acc 8902%num(A.lane_store view)));
   first[exact(W.zero_zext _ _ Alias)|exact(W.zero_sext _ _ Alias)|exact(W.zero_zext _ _ Seed)|exact(W.zero_sext _ _ Seed)]. }
 have FitZero:=W.zero_fit(Fuint 64)_ Zero.
 have Shape:size(C.fit(Fuint 64)(C.value(B.driver k)(A.lane_store view)(V.view_types view)))= 64 by rewrite P.fit_uint_low size_low.
 have Word:=is_zero_zeros FitZero. rewrite Shape in Word. exact(Logic.eq_trans Next Word).
Qed.
End Actual.
End ReferenceMipCSRZeroStep.
Print Assumptions ReferenceMipCSRZeroStep.initial_zero.
Print Assumptions ReferenceMipCSRZeroStep.combinational_zero.
Print Assumptions ReferenceMipCSRZeroStep.next_zero.
