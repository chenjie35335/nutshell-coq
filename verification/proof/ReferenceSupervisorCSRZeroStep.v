From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel ActualRegisterLane LoExpressionFacts.
From NutProof Require ReferenceSupervisorCSRBindings ReferenceZeroValueCone ReferenceFrontendIMCSRChoice FrontendIMInstructionDomain MisaNonCSRReferenceStep RFInitializationBase ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutProof Require DUTLSUMisalignmentStable MscratchWriteOwnerSignal.
Module ReferenceSupervisorCSRZeroStep.











Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.pending;cbn[NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.statements List.In];tauto.
Theorem initial_zero choices inputs states k:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 exists state,firrtl.LoCircuit.LoCircuit.state_at[::]states=Some state /\Store.acc(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.reg k)(firrtl.LoCircuit.LoCircuit.current_values state)=zeros 64 /\Store.acc(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.reg k)(firrtl.LoCircuit.LoCircuit.next_registers state)=zeros 64.
Proof.
 move=>Run. exact(RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.reg k)64 8903%num(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.decl_prefix k)(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.decl_suffix k)(erefl _)(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.decl_split k)(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.decl_after k)(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.pending_frame k)Run).
Qed.
Theorem first_zero choices reset_inputs initial phase inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states)k:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->Store.acc(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.reg k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=>Initialize. have[state[Root[_ Next]]]:=initial_zero choices reset_inputs initial k Initialize.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.reg k)64 8903%num(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.decl_prefix k)(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.decl_suffix k)state Root(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.decl_split k)(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.decl_after k)(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.pending_frame k).
 by rewrite Carry Next.
Qed.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem delegation_zero:
 Store.acc 9677%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->is_zero(Store.acc 14872%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Medeleg.
 have WireType:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view 9678%num(Fuint 64)ltac:(rewrite type_env_filter NutCoreSegmentCertificates.nut_segment_declarations_correct;exact NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.delegation_wire_initial)NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.delegation_wire_frame.
 have Wire:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 9678%num 9677%num 64 ltac:(member)WireType.
 have OldNode:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14650%num(@Eref VarOrder.T 9678%num)ltac:(member).
 have[OldType OldValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ OldNode Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in OldType. rewrite WireType in OldType.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in OldValue. cbn[LoFirrtl.type_of_fexpr]in OldValue. rewrite WireType Wire Medeleg in OldValue.
 have OldZero:Store.acc 14650%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 by exact OldValue.
 have Shift:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 22225%num(@Eprim_binop VarOrder.T Bdshr(@Eref VarOrder.T 14650%num)(@Eref VarOrder.T 14917%num))ltac:(member).
 have[ShiftType ShiftValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Shift Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in ShiftType. rewrite OldType in ShiftType.
 change(TE.vtyp 22225%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in ShiftType.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in ShiftValue. cbn[LoFirrtl.type_of_fexpr]in ShiftValue. rewrite OldType OldZero in ShiftValue.
 have ShiftIsZero:is_zero(Store.acc 22225%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite ShiftValue. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. destruct(TE.vtyp 14917%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view));cbn[LoFirrtl.ebinop_op];rewrite ?shrB_zeros ?zeros_is_zero;reflexivity. }
 have Width:size(Store.acc 22225%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64.
 { rewrite ShiftValue NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have ShiftZero:=is_zero_zeros ShiftIsZero. rewrite Width in ShiftZero.
 have Bit:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 22224%num(@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T 22225%num))ltac:(member).
 have[_ BitValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Bit Logic.eq_refl.
 rewrite DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in BitValue.
 cbn[LoFirrtl.type_of_fexpr]in BitValue. rewrite ?ShiftType ShiftZero in BitValue.
 have BitZero:is_zero(Store.acc 22224%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite BitValue;vm_compute;reflexivity.
 exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 14872%num 22224%num 22223%num ltac:(member)BitZero).
Qed.
Theorem combinational_zero k:
 is_zero(Store.acc(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.reg k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 is_zero(Store.acc 14872%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.alias k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\is_zero(Store.acc(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.output k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\is_zero(Store.acc(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.seed k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Current IM NoSTrap. destruct k;cbn[NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.reg NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.alias NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.output NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.seed]in Current|-*.
 - have ZWire:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.connection_zero view 9656%num 9655%num Current(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 9656%num(@Eref VarOrder.T 9655%num)ltac:(member)).
   have Z16097:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.ref_zero view 16097%num 9656%num ZWire(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 16097%num(@Eref VarOrder.T 9656%num)ltac:(member)).
   have ZRoot:is_zero(Store.acc 21084%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
     - exact(NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.mux_zero view 21084%num 9772%num 21085%num 16097%num ltac:(rewrite Valid;exact Z16097)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 21084%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (21085%num)) (@Eref VarOrder.T (16097%num)))ltac:(member))).
     - have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z21117:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.mux_zero view 21117%num 19917%num 21124%num 16097%num ltac:(rewrite C19917;exact Z16097)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 21117%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (21124%num)) (@Eref VarOrder.T (16097%num)))ltac:(member)).
       have Z21110:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.mux_zero view 21110%num 18992%num 21118%num 21117%num ltac:(rewrite C18992;exact Z21117)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 21110%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (21118%num)) (@Eref VarOrder.T (21117%num)))ltac:(member)).
       have Z21104:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.mux_zero view 21104%num 18066%num 21111%num 21110%num ltac:(rewrite C18066;exact Z21110)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 21104%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (21111%num)) (@Eref VarOrder.T (21110%num)))ltac:(member)).
       have Z21097:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.mux_zero view 21097%num 17133%num 21105%num 21104%num ltac:(rewrite C17133;exact Z21104)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 21097%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (21105%num)) (@Eref VarOrder.T (21104%num)))ltac:(member)).
       have Z21090:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.mux_zero view 21090%num 16207%num 21098%num 21097%num ltac:(rewrite C16207;exact Z21097)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 21090%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (21098%num)) (@Eref VarOrder.T (21097%num)))ltac:(member)).
       have Z21086:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.mux_zero view 21086%num 15276%num 21091%num 21090%num ltac:(rewrite C15276;exact Z21090)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 21086%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (21091%num)) (@Eref VarOrder.T (21090%num)))ltac:(member)).
       have Z21087:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.mux_zero view 21087%num 14872%num 21088%num 21086%num ltac:(rewrite NoSTrap;exact Z21086)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 21087%num (@Emux VarOrder.T (@Eref VarOrder.T (14872%num)) (@Eref VarOrder.T (21088%num)) (@Eref VarOrder.T (21086%num)))ltac:(member)).
       have Z21085:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.mux_zero view 21085%num 14810%num 21087%num 21086%num ltac:(destruct(is_zero(Store.acc 14810%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));[exact Z21086|exact Z21087])(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 21085%num (@Emux VarOrder.T (@Eref VarOrder.T (14810%num)) (@Eref VarOrder.T (21087%num)) (@Eref VarOrder.T (21086%num)))ltac:(member)).
       exact(NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.mux_zero view 21084%num 9772%num 21085%num 16097%num ltac:(rewrite Valid;exact Z21085)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 21084%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (21085%num)) (@Eref VarOrder.T (16097%num)))ltac:(member))). }
   have ZStage:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.ref_zero view 10184%num 21084%num ZRoot(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10184%num(@Eref VarOrder.T 21084%num)ltac:(member)).
   have ZAlias:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.connection_zero view 9806%num 10184%num ZStage(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 9806%num(@Eref VarOrder.T 10184%num)ltac:(member)).
   have ZOut:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.connection_zero view 8963%num 9806%num ZAlias(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8963%num(@Eref VarOrder.T 9806%num)ltac:(member)).
   have[_ Constant]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 10127%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10127%num(@Econst VarOrder.T(Fuint 64)(zeros 64))ltac:(member))Logic.eq_refl.
   have ZConst:is_zero(Store.acc 10127%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Constant NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit;exact(zeros_is_zero 64).
   have ZSeed:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.ref_zero view 9807%num 10127%num ZConst(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 9807%num(@Eref VarOrder.T 10127%num)ltac:(member)).
   exact(conj ZAlias(conj ZOut ZSeed)).
 - have ZWire:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.connection_zero view 9660%num 9659%num Current(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 9660%num(@Eref VarOrder.T 9659%num)ltac:(member)).
   have Z14888:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.ref_zero view 14888%num 9660%num ZWire(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14888%num(@Eref VarOrder.T 9660%num)ltac:(member)).
   have ZRoot:is_zero(Store.acc 14887%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
     - exact(NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.mux_zero view 14887%num 9772%num 14889%num 14888%num ltac:(rewrite Valid;exact Z14888)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14887%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14889%num)) (@Eref VarOrder.T (14888%num)))ltac:(member))).
     - have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z19015:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.mux_zero view 19015%num 19917%num 19929%num 14888%num ltac:(rewrite C19917;exact Z14888)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 19015%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19929%num)) (@Eref VarOrder.T (14888%num)))ltac:(member)).
       have Z18089:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.mux_zero view 18089%num 18992%num 19016%num 19015%num ltac:(rewrite C18992;exact Z19015)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 18089%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (19016%num)) (@Eref VarOrder.T (19015%num)))ltac:(member)).
       have Z17156:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.mux_zero view 17156%num 18066%num 18090%num 18089%num ltac:(rewrite C18066;exact Z18089)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 17156%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18090%num)) (@Eref VarOrder.T (18089%num)))ltac:(member)).
       have Z16230:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.mux_zero view 16230%num 17133%num 17157%num 17156%num ltac:(rewrite C17133;exact Z17156)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 16230%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17157%num)) (@Eref VarOrder.T (17156%num)))ltac:(member)).
       have Z15299:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.mux_zero view 15299%num 16207%num 16231%num 16230%num ltac:(rewrite C16207;exact Z16230)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 15299%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16231%num)) (@Eref VarOrder.T (16230%num)))ltac:(member)).
       have Z14890:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.mux_zero view 14890%num 15276%num 15300%num 15299%num ltac:(rewrite C15276;exact Z15299)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14890%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15300%num)) (@Eref VarOrder.T (15299%num)))ltac:(member)).
       have Z14891:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.mux_zero view 14891%num 14872%num 14892%num 14890%num ltac:(rewrite NoSTrap;exact Z14890)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14891%num (@Emux VarOrder.T (@Eref VarOrder.T (14872%num)) (@Eref VarOrder.T (14892%num)) (@Eref VarOrder.T (14890%num)))ltac:(member)).
       have Z14889:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.mux_zero view 14889%num 14810%num 14891%num 14890%num ltac:(destruct(is_zero(Store.acc 14810%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));[exact Z14890|exact Z14891])(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14889%num (@Emux VarOrder.T (@Eref VarOrder.T (14810%num)) (@Eref VarOrder.T (14891%num)) (@Eref VarOrder.T (14890%num)))ltac:(member)).
       exact(NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.mux_zero view 14887%num 9772%num 14889%num 14888%num ltac:(rewrite Valid;exact Z14889)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14887%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14889%num)) (@Eref VarOrder.T (14888%num)))ltac:(member))). }
   have ZStage:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.ref_zero view 10186%num 14887%num ZRoot(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10186%num(@Eref VarOrder.T 14887%num)ltac:(member)).
   have ZAlias:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.connection_zero view 9810%num 10186%num ZStage(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 9810%num(@Eref VarOrder.T 10186%num)ltac:(member)).
   have ZOut:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.connection_zero view 8969%num 9810%num ZAlias(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8969%num(@Eref VarOrder.T 9810%num)ltac:(member)).
   have[_ Constant]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 10129%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10129%num(@Econst VarOrder.T(Fuint 64)(zeros 64))ltac:(member))Logic.eq_refl.
   have ZConst:is_zero(Store.acc 10129%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Constant NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit;exact(zeros_is_zero 64).
   have ZSeed:=NutProof.ReferenceZeroValueCone.ReferenceZeroValueCone.ref_zero view 9811%num 10129%num ZConst(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 9811%num(@Eref VarOrder.T 10129%num)ltac:(member)).
   exact(conj ZAlias(conj ZOut ZSeed)).
Qed.
Theorem output_zero k:
 is_zero(Store.acc(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.reg k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 is_zero(Store.acc 14872%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.output k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=>Current IM NoSTrap. have[_[Zero _]]:=combinational_zero k Current IM NoSTrap.
 have OutputType:TE.vtyp(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.output k)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 { apply(NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
   - rewrite type_env_filter nut_segment_declarations_correct. exact(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.initial_output k).
   - exact(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.frame_output k). }
 have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.output k)(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.alias k)64 ltac:(apply NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.pending;destruct k;cbn[NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.output NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.alias NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.statements List.In];tauto)OutputType.
 have Shape:size(Store.acc(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.output k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64 by rewrite Alias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Word:=is_zero_zeros Zero. by rewrite Shape in Word.
Qed.
Theorem next_zero k:
 is_zero(Store.acc(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.reg k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 is_zero(Store.acc 14872%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.reg k)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 64.
Proof.
 move=>Current IM NoSTrap. have[Alias[_ Seed]]:=combinational_zero k Current IM NoSTrap.
 have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.reg k)64 8903%num(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.decl_prefix k)(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.decl_suffix k)(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.drive_prefix k)(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.drive_suffix k)(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.driver k)(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.decl_split k)(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.drive_split k)(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.is_reg k)(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.decl_before k)(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.decl_after k)(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.drive_after k).
 rewrite(firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.driver k)choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.reg k))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)ltac:(destruct k;reflexivity))in Value.
 have Same:=Some_inj Value. rewrite -Same in Next.
 have Zero:is_zero(firrtl.LoCircuit.LoCircuit.value(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.driver k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))=true.
 { unfold NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.driver. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref. cbn[LoFirrtl.type_of_fexpr].
   destruct(TE.vtyp(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.seed k)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view));destruct(TE.vtyp(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.alias k)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view));try reflexivity;
   case:(is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));
   first[exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ Alias)|exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext _ _ Alias)|exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ Seed)|exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext _ _ Seed)]. }
 have FitZero:=NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit(Fuint 64)_ Zero.
 have Shape:size(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(firrtl.LoCircuit.LoCircuit.value(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.driver k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)))= 64 by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Word:=is_zero_zeros FitZero. rewrite Shape in Word. exact(Logic.eq_trans Next Word).
Qed.
End Actual.
End ReferenceSupervisorCSRZeroStep.
Print Assumptions ReferenceSupervisorCSRZeroStep.initial_zero.
Print Assumptions ReferenceSupervisorCSRZeroStep.combinational_zero.
Print Assumptions ReferenceSupervisorCSRZeroStep.next_zero.
