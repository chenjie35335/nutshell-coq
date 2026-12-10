From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel ActualRegisterLane LoExpressionFacts.
From NutProof Require ReferenceSupervisorCSRBindings ReferenceMemoryZeroWriteValues ReferenceFrontendIMCSRChoice FrontendIMInstructionDomain MisaNonCSRReferenceStep RFInitializationBase ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutProof Require DUTLSUMisalignmentStable MscratchWriteOwnerSignal.
Module ReferenceSupervisorCSRZeroStep.
Module B:=ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.
Module K:=DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.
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
Theorem delegation_zero:
 Store.acc 9677%num(A.lane_store view)=zeros 64 ->is_zero(Store.acc 14872%num(A.lane_store view))=true.
Proof.
 move=>Medeleg.
 have WireType:=A.lane_type_from_frame view 9678%num(Fuint 64)ltac:(rewrite type_env_filter NutCoreSegmentCertificates.nut_segment_declarations_correct;exact B.delegation_wire_initial)B.delegation_wire_frame.
 have Wire:=A.lane_reference_connection view 9678%num 9677%num 64 ltac:(member)WireType.
 have OldNode:=V.view_nodes view 14650%num(@Eref VarOrder.T 9678%num)ltac:(member).
 have[OldType OldValue]:=P.node_legacy _ _ _ _ _ _ _ OldNode Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in OldType. rewrite WireType in OldType.
 rewrite P.value_ref in OldValue. cbn[LoFirrtl.type_of_fexpr]in OldValue. rewrite WireType Wire Medeleg in OldValue.
 have OldZero:Store.acc 14650%num(A.lane_store view)=zeros 64 by exact OldValue.
 have Shift:=V.view_nodes view 22225%num(@Eprim_binop VarOrder.T Bdshr(@Eref VarOrder.T 14650%num)(@Eref VarOrder.T 14917%num))ltac:(member).
 have[ShiftType ShiftValue]:=P.node_legacy _ _ _ _ _ _ _ Shift Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in ShiftType. rewrite OldType in ShiftType.
 change(TE.vtyp 22225%num(V.view_types view)=Fuint 64)in ShiftType.
 rewrite LoExpressionFacts.value_binary !P.value_ref in ShiftValue. cbn[LoFirrtl.type_of_fexpr]in ShiftValue. rewrite OldType OldZero in ShiftValue.
 have ShiftIsZero:is_zero(Store.acc 22225%num(A.lane_store view))=true.
 { rewrite ShiftValue. apply W.zero_fit. destruct(TE.vtyp 14917%num(V.view_types view));cbn[LoFirrtl.ebinop_op];rewrite ?shrB_zeros ?zeros_is_zero;reflexivity. }
 have Width:size(Store.acc 22225%num(A.lane_store view))= 64.
 { rewrite ShiftValue P.fit_uint_low size_low. reflexivity. }
 have ShiftZero:=is_zero_zeros ShiftIsZero. rewrite Width in ShiftZero.
 have Bit:=V.view_nodes view 22224%num(@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T 22225%num))ltac:(member).
 have[_ BitValue]:=P.node_legacy _ _ _ _ _ _ _ Bit Logic.eq_refl.
 rewrite DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary P.value_ref in BitValue.
 cbn[LoFirrtl.type_of_fexpr]in BitValue. rewrite ?ShiftType ShiftZero in BitValue.
 have BitZero:is_zero(Store.acc 22224%num(A.lane_store view))=true by rewrite BitValue;vm_compute;reflexivity.
 exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 14872%num 22224%num 22223%num ltac:(member)BitZero).
Qed.
Theorem combinational_zero k:
 is_zero(Store.acc(B.reg k)(A.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(A.lane_store view))=false ->D.im_word(Store.acc 9773%num(A.lane_store view))) ->
 is_zero(Store.acc 14872%num(A.lane_store view))=true ->
 is_zero(Store.acc(B.alias k)(A.lane_store view))=true /\is_zero(Store.acc(B.output k)(A.lane_store view))=true /\is_zero(Store.acc(B.seed k)(A.lane_store view))=true.
Proof.
 move=>Current IM NoSTrap. destruct k;cbn[B.reg B.alias B.output B.seed]in Current|-*.
 - have ZWire:=Z.connection_zero view 9656%num 9655%num Current(V.view_connections view 9656%num(@Eref VarOrder.T 9655%num)ltac:(member)).
   have Z16097:=Z.ref_zero view 16097%num 9656%num ZWire(V.view_nodes view 16097%num(@Eref VarOrder.T 9656%num)ltac:(member)).
   have ZRoot:is_zero(Store.acc 21084%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 21084%num 9772%num 21085%num 16097%num ltac:(rewrite Valid;exact Z16097)(V.view_nodes view 21084%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (21085%num)) (@Eref VarOrder.T (16097%num)))ltac:(member))).
     - have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z21117:=Z.mux_zero view 21117%num 19917%num 21124%num 16097%num ltac:(rewrite C19917;exact Z16097)(V.view_nodes view 21117%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (21124%num)) (@Eref VarOrder.T (16097%num)))ltac:(member)).
       have Z21110:=Z.mux_zero view 21110%num 18992%num 21118%num 21117%num ltac:(rewrite C18992;exact Z21117)(V.view_nodes view 21110%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (21118%num)) (@Eref VarOrder.T (21117%num)))ltac:(member)).
       have Z21104:=Z.mux_zero view 21104%num 18066%num 21111%num 21110%num ltac:(rewrite C18066;exact Z21110)(V.view_nodes view 21104%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (21111%num)) (@Eref VarOrder.T (21110%num)))ltac:(member)).
       have Z21097:=Z.mux_zero view 21097%num 17133%num 21105%num 21104%num ltac:(rewrite C17133;exact Z21104)(V.view_nodes view 21097%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (21105%num)) (@Eref VarOrder.T (21104%num)))ltac:(member)).
       have Z21090:=Z.mux_zero view 21090%num 16207%num 21098%num 21097%num ltac:(rewrite C16207;exact Z21097)(V.view_nodes view 21090%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (21098%num)) (@Eref VarOrder.T (21097%num)))ltac:(member)).
       have Z21086:=Z.mux_zero view 21086%num 15276%num 21091%num 21090%num ltac:(rewrite C15276;exact Z21090)(V.view_nodes view 21086%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (21091%num)) (@Eref VarOrder.T (21090%num)))ltac:(member)).
       have Z21087:=Z.mux_zero view 21087%num 14872%num 21088%num 21086%num ltac:(rewrite NoSTrap;exact Z21086)(V.view_nodes view 21087%num (@Emux VarOrder.T (@Eref VarOrder.T (14872%num)) (@Eref VarOrder.T (21088%num)) (@Eref VarOrder.T (21086%num)))ltac:(member)).
       have Z21085:=Z.mux_zero view 21085%num 14810%num 21087%num 21086%num ltac:(destruct(is_zero(Store.acc 14810%num(A.lane_store view)));[exact Z21086|exact Z21087])(V.view_nodes view 21085%num (@Emux VarOrder.T (@Eref VarOrder.T (14810%num)) (@Eref VarOrder.T (21087%num)) (@Eref VarOrder.T (21086%num)))ltac:(member)).
       exact(Z.mux_zero view 21084%num 9772%num 21085%num 16097%num ltac:(rewrite Valid;exact Z21085)(V.view_nodes view 21084%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (21085%num)) (@Eref VarOrder.T (16097%num)))ltac:(member))). }
   have ZStage:=Z.ref_zero view 10184%num 21084%num ZRoot(V.view_nodes view 10184%num(@Eref VarOrder.T 21084%num)ltac:(member)).
   have ZAlias:=Z.connection_zero view 9806%num 10184%num ZStage(V.view_connections view 9806%num(@Eref VarOrder.T 10184%num)ltac:(member)).
   have ZOut:=Z.connection_zero view 8963%num 9806%num ZAlias(V.view_connections view 8963%num(@Eref VarOrder.T 9806%num)ltac:(member)).
   have[_ Constant]:=P.node_legacy _ _ _ _ _ 10127%num _ (V.view_nodes view 10127%num(@Econst VarOrder.T(Fuint 64)(zeros 64))ltac:(member))Logic.eq_refl.
   have ZConst:is_zero(Store.acc 10127%num(A.lane_store view))=true by rewrite Constant P.value_literal;apply W.zero_fit;exact(zeros_is_zero 64).
   have ZSeed:=Z.ref_zero view 9807%num 10127%num ZConst(V.view_nodes view 9807%num(@Eref VarOrder.T 10127%num)ltac:(member)).
   exact(conj ZAlias(conj ZOut ZSeed)).
 - have ZWire:=Z.connection_zero view 9660%num 9659%num Current(V.view_connections view 9660%num(@Eref VarOrder.T 9659%num)ltac:(member)).
   have Z14888:=Z.ref_zero view 14888%num 9660%num ZWire(V.view_nodes view 14888%num(@Eref VarOrder.T 9660%num)ltac:(member)).
   have ZRoot:is_zero(Store.acc 14887%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 14887%num 9772%num 14889%num 14888%num ltac:(rewrite Valid;exact Z14888)(V.view_nodes view 14887%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14889%num)) (@Eref VarOrder.T (14888%num)))ltac:(member))).
     - have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z19015:=Z.mux_zero view 19015%num 19917%num 19929%num 14888%num ltac:(rewrite C19917;exact Z14888)(V.view_nodes view 19015%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19929%num)) (@Eref VarOrder.T (14888%num)))ltac:(member)).
       have Z18089:=Z.mux_zero view 18089%num 18992%num 19016%num 19015%num ltac:(rewrite C18992;exact Z19015)(V.view_nodes view 18089%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (19016%num)) (@Eref VarOrder.T (19015%num)))ltac:(member)).
       have Z17156:=Z.mux_zero view 17156%num 18066%num 18090%num 18089%num ltac:(rewrite C18066;exact Z18089)(V.view_nodes view 17156%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18090%num)) (@Eref VarOrder.T (18089%num)))ltac:(member)).
       have Z16230:=Z.mux_zero view 16230%num 17133%num 17157%num 17156%num ltac:(rewrite C17133;exact Z17156)(V.view_nodes view 16230%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17157%num)) (@Eref VarOrder.T (17156%num)))ltac:(member)).
       have Z15299:=Z.mux_zero view 15299%num 16207%num 16231%num 16230%num ltac:(rewrite C16207;exact Z16230)(V.view_nodes view 15299%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16231%num)) (@Eref VarOrder.T (16230%num)))ltac:(member)).
       have Z14890:=Z.mux_zero view 14890%num 15276%num 15300%num 15299%num ltac:(rewrite C15276;exact Z15299)(V.view_nodes view 14890%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15300%num)) (@Eref VarOrder.T (15299%num)))ltac:(member)).
       have Z14891:=Z.mux_zero view 14891%num 14872%num 14892%num 14890%num ltac:(rewrite NoSTrap;exact Z14890)(V.view_nodes view 14891%num (@Emux VarOrder.T (@Eref VarOrder.T (14872%num)) (@Eref VarOrder.T (14892%num)) (@Eref VarOrder.T (14890%num)))ltac:(member)).
       have Z14889:=Z.mux_zero view 14889%num 14810%num 14891%num 14890%num ltac:(destruct(is_zero(Store.acc 14810%num(A.lane_store view)));[exact Z14890|exact Z14891])(V.view_nodes view 14889%num (@Emux VarOrder.T (@Eref VarOrder.T (14810%num)) (@Eref VarOrder.T (14891%num)) (@Eref VarOrder.T (14890%num)))ltac:(member)).
       exact(Z.mux_zero view 14887%num 9772%num 14889%num 14888%num ltac:(rewrite Valid;exact Z14889)(V.view_nodes view 14887%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14889%num)) (@Eref VarOrder.T (14888%num)))ltac:(member))). }
   have ZStage:=Z.ref_zero view 10186%num 14887%num ZRoot(V.view_nodes view 10186%num(@Eref VarOrder.T 14887%num)ltac:(member)).
   have ZAlias:=Z.connection_zero view 9810%num 10186%num ZStage(V.view_connections view 9810%num(@Eref VarOrder.T 10186%num)ltac:(member)).
   have ZOut:=Z.connection_zero view 8969%num 9810%num ZAlias(V.view_connections view 8969%num(@Eref VarOrder.T 9810%num)ltac:(member)).
   have[_ Constant]:=P.node_legacy _ _ _ _ _ 10129%num _ (V.view_nodes view 10129%num(@Econst VarOrder.T(Fuint 64)(zeros 64))ltac:(member))Logic.eq_refl.
   have ZConst:is_zero(Store.acc 10129%num(A.lane_store view))=true by rewrite Constant P.value_literal;apply W.zero_fit;exact(zeros_is_zero 64).
   have ZSeed:=Z.ref_zero view 9811%num 10129%num ZConst(V.view_nodes view 9811%num(@Eref VarOrder.T 10129%num)ltac:(member)).
   exact(conj ZAlias(conj ZOut ZSeed)).
Qed.
Theorem output_zero k:
 is_zero(Store.acc(B.reg k)(A.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(A.lane_store view))=false ->D.im_word(Store.acc 9773%num(A.lane_store view))) ->
 is_zero(Store.acc 14872%num(A.lane_store view))=true ->
 Store.acc(B.output k)(A.lane_store view)=zeros 64.
Proof.
 move=>Current IM NoSTrap. have[_[Zero _]]:=combinational_zero k Current IM NoSTrap.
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
 is_zero(Store.acc 14872%num(A.lane_store view))=true ->
 Store.acc(B.reg k)(C.next_registers(V.view_state view))=zeros 64.
Proof.
 move=>Current IM NoSTrap. have[Alias[_ Seed]]:=combinational_zero k Current IM NoSTrap.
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
End ReferenceSupervisorCSRZeroStep.
Print Assumptions ReferenceSupervisorCSRZeroStep.initial_zero.
Print Assumptions ReferenceSupervisorCSRZeroStep.combinational_zero.
Print Assumptions ReferenceSupervisorCSRZeroStep.next_zero.
