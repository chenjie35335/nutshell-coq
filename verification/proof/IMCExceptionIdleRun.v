From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require Import BareTLBValidBindings ValueFlowCertificates ValueFlowTypedTargets
 DUTLSUSATPRoute ParameterizedRFTransitionCone MscratchWriteOwnerSignal MscratchWriteOwnerZero
 RFInitializationBase FrontendIMCLegalInstructionDomain LoadSynchronizedReceiptExecution
 DUTMemoryQueryEmptyIdleStep DUTMemoryRequestPipelineRegisters DUTMemoryRequestPipelineRegistersCarry
 DUTMemoryRequestPipelineInitialFaultClear DUTLSUPFRoute DUTPageFaultSources.
From NutProof Require IMCExceptionCSRRun.
Module IMCExceptionIdleRun.
(* Local VM and valid-register circuit from BareTLBValidLocal. Its only
   state requirements are SATP zero and the old valid bit clear. *)
Definition word(k:BareTLBValidBindings.BareTLBValidBindings.kind):VarOrder.T:=match k with BareTLBValidBindings.BareTLBValidBindings.DataTLB=>3602%num|BareTLBValidBindings.BareTLBValidBindings.InstTLB=>5744%num end.
Definition guard(k:BareTLBValidBindings.BareTLBValidBindings.kind):VarOrder.T:=match k with BareTLBValidBindings.BareTLBValidBindings.DataTLB=>3733%num|BareTLBValidBindings.BareTLBValidBindings.InstTLB=>5867%num end.
Definition vm(k:BareTLBValidBindings.BareTLBValidBindings.kind):VarOrder.T:=match k with BareTLBValidBindings.BareTLBValidBindings.DataTLB=>3626%num|BareTLBValidBindings.BareTLBValidBindings.InstTLB=>5845%num end.
Definition vm_nodes k:seq LoCircuit.LoCircuit.stmt:=match k with BareTLBValidBindings.BareTLBValidBindings.DataTLB=>[::lo_module_0_stmt_61396;lo_module_0_stmt_61400;lo_module_0_stmt_61401;lo_module_0_stmt_61402]|BareTLBValidBindings.BareTLBValidBindings.InstTLB=>[::lo_module_0_stmt_58860;lo_module_0_stmt_58864;lo_module_0_stmt_58865;lo_module_0_stmt_58866]end.
Definition vm_frontier k:seq(VarOrder.T*(fgtyp*bits)):=[::(word k,(Fuint 64,zeros 64))].
Lemma vm_certificate k:ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target(guard k)(Fuint 1)[::false](ValueFlowCertificates.ValueFlowCertificates.run_value_flow(vm_frontier k)(vm_nodes k))=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Ltac member:=apply BareTLBValidBindings.BareTLBValidBindings.pending;cbn[BareTLBValidBindings.BareTLBValidBindings.statements List.In];tauto.
Ltac field:=apply BareTLBValidBindings.BareTLBValidBindings.field_type;cbn[BareTLBValidBindings.BareTLBValidBindings.fields List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma word_zero k:
 Store.acc 41867%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 TE.vtyp(word k)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\ Store.acc(word k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=>SATP.
 have Top:Store.acc 66%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
 { rewrite(DUTLSUSATPRoute.DUTLSUSATPRoute.alias_66 view)(DUTLSUSATPRoute.DUTLSUSATPRoute.alias_1755 view)(DUTLSUSATPRoute.DUTLSUSATPRoute.alias_8157 view)(DUTLSUSATPRoute.DUTLSUSATPRoute.alias_41676 view)SATP. reflexivity. }
 destruct k;cbn[word].
 - have[Typ _]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3602%num(@Eref VarOrder.T 67%num)ltac:(member).
   cbn[LoFirrtl.type_of_fexpr]in Typ. rewrite(BareTLBValidBindings.BareTLBValidBindings.field_type view 67%num(Fuint 64)ltac:(cbn[BareTLBValidBindings.BareTLBValidBindings.fields List.In];tauto))in Typ.
   split;first exact Typ. rewrite(DUTLSUSATPRoute.DUTLSUSATPRoute.alias_3602 view)(DUTLSUSATPRoute.DUTLSUSATPRoute.alias_67 view)Top. reflexivity.
 - have Wire:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 160%num 66%num 64 ltac:(member)ltac:(field).
   have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5744%num(@Eref VarOrder.T 160%num)ltac:(member).
   have[Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
   have SourceType:TE.vtyp 160%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by field.
   cbn[LoFirrtl.type_of_fexpr]in Typ. rewrite SourceType in Typ. split;first exact Typ.
   rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref. cbn[LoFirrtl.type_of_fexpr]. by rewrite SourceType Wire Top.
Qed.
Lemma vm_equations k:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))(vm_nodes k).
Proof.
 apply List.Forall_forall. move=>st In. destruct k;cbn[vm_nodes List.In]in In;
 repeat destruct In as[Same|In];try contradiction;subst st;apply ActualFlatEdgeView.ActualFlatEdgeView.view_nodes;member.
Qed.
Lemma mode_guard_zero k:
 Store.acc 41867%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 TE.vtyp(guard k)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\ Store.acc(guard k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>SATP. have[Typ Zero]:=word_zero k SATP.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(vm_frontier k).
 { constructor;[exact(conj Typ Zero)|constructor]. }
 exact(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound(vm_frontier k)(vm_nodes k)(guard k)(Fuint 1)[::false]choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)Front(vm_equations k)(vm_certificate k)).
Qed.
Lemma vm_zero k:
 Store.acc 41867%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 TE.vtyp(vm k)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\ is_zero(Store.acc(vm k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>SATP. have[GT GZ]:=mode_guard_zero k SATP.
 destruct k;cbn[guard vm]in GT,GZ|-*.
 - have[OtherType _]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3732%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (75%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]))ltac:(member).
   change(TE.vtyp 3732%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in OtherType.
   have[Typ _]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3626%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 3733%num)(@Eref VarOrder.T 3732%num))ltac:(member).
   cbn[LoFirrtl.type_of_fexpr]in Typ. rewrite GT OtherType in Typ. split;first exact Typ.
   apply(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 3626%num 3733%num 3732%num ltac:(member)). by rewrite GZ.
 - have[OtherType _]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5866%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (168%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]))ltac:(member).
   change(TE.vtyp 5866%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in OtherType.
   have[Typ _]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5845%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 5867%num)(@Eref VarOrder.T 5866%num))ltac:(member).
   cbn[LoFirrtl.type_of_fexpr]in Typ. rewrite GT OtherType in Typ. split;first exact Typ.
   apply(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 5845%num 5867%num 5866%num ltac:(member)). by rewrite GZ.
Qed.
Lemma mux_literal_zero sink select bit rhs:
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T select)(@Econst VarOrder.T(Fuint 1)[::bit])(@Eref VarOrder.T rhs)))BareTLBValidBindings.BareTLBValidBindings.statements ->
 (bit=false \/is_zero(Store.acc select(ActualRegisterLane.ActualRegisterLane.lane_store view))=true) ->
 is_zero(Store.acc rhs(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Member Condition Zero.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ (BareTLBValidBindings.BareTLBValidBindings.pending _ Member).
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 rewrite Value. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal. cbn[LoFirrtl.type_of_fexpr].
 case Selected:(is_zero(Store.acc select(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - destruct(TE.vtyp rhs(ActualFlatEdgeView.ActualFlatEdgeView.view_types view));try reflexivity;first[exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ Zero)|exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext _ _ Zero)].
 - have BFalse:bit=false by destruct Condition as[Eq|Impossible];[exact Eq|rewrite Selected in Impossible;discriminate].
   subst bit. destruct(TE.vtyp rhs(ActualFlatEdgeView.ActualFlatEdgeView.view_types view));try reflexivity;first[apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext;reflexivity|apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext;reflexivity].
Qed.
Theorem next_payload_zero k:
 Store.acc 41867%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 Store.acc(BareTLBValidBindings.BareTLBValidBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 is_zero(Store.acc(BareTLBValidBindings.BareTLBValidBindings.next_node k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>SATP Current. have[VMType VMZero]:=vm_zero k SATP.
 destruct k;cbn[BareTLBValidBindings.BareTLBValidBindings.reg BareTLBValidBindings.BareTLBValidBindings.next_node vm]in Current,VMType,VMZero|-*.
 - have[TLeft _]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3730%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 106%num)(@Eref VarOrder.T 3713%num))ltac:(member).
   cbn[LoFirrtl.type_of_fexpr]in TLeft. rewrite(BareTLBValidBindings.BareTLBValidBindings.field_type view 106%num(Fuint 1)ltac:(cbn[BareTLBValidBindings.BareTLBValidBindings.fields List.In];tauto))(BareTLBValidBindings.BareTLBValidBindings.field_type view 3713%num(Fuint 1)ltac:(cbn[BareTLBValidBindings.BareTLBValidBindings.fields List.In];tauto))in TLeft.
   have Gate:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3729%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 3730%num)(@Eref VarOrder.T 3626%num))ltac:(member).
   have[_ GateValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Gate Logic.eq_refl.
   rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in GateValue. cbn[LoFirrtl.type_of_fexpr]in GateValue. rewrite TLeft VMType in GateValue.
   have NoCapture:is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { rewrite GateValue. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_uint_right _ _ _ _ VMZero). }
   have Old:is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Current.
   have Hold:=mux_literal_zero 3728%num 3731%num false 3566%num ltac:(cbn[BareTLBValidBindings.BareTLBValidBindings.statements List.In];tauto)(or_introl Logic.eq_refl)Old.
   have Update:=mux_literal_zero 3727%num 3729%num true 3728%num ltac:(cbn[BareTLBValidBindings.BareTLBValidBindings.statements List.In];tauto)(or_intror NoCapture)Hold.
   exact(mux_literal_zero 3565%num 76%num false 3727%num ltac:(cbn[BareTLBValidBindings.BareTLBValidBindings.statements List.In];tauto)(or_introl Logic.eq_refl)Update).
 - have[TLeft _]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5864%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 204%num)(@Eref VarOrder.T 5858%num))ltac:(member).
   cbn[LoFirrtl.type_of_fexpr]in TLeft. rewrite(BareTLBValidBindings.BareTLBValidBindings.field_type view 204%num(Fuint 1)ltac:(cbn[BareTLBValidBindings.BareTLBValidBindings.fields List.In];tauto))(BareTLBValidBindings.BareTLBValidBindings.field_type view 5858%num(Fuint 1)ltac:(cbn[BareTLBValidBindings.BareTLBValidBindings.fields List.In];tauto))in TLeft.
   have Gate:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5863%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 5864%num)(@Eref VarOrder.T 5845%num))ltac:(member).
   have[_ GateValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Gate Logic.eq_refl.
   rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in GateValue. cbn[LoFirrtl.type_of_fexpr]in GateValue. rewrite TLeft VMType in GateValue.
   have NoCapture:is_zero(Store.acc 5863%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { rewrite GateValue. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_uint_right _ _ _ _ VMZero). }
   have Old:is_zero(Store.acc 5709%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Current.
   have Hold:=mux_literal_zero 5862%num 5865%num false 5709%num ltac:(cbn[BareTLBValidBindings.BareTLBValidBindings.statements List.In];tauto)(or_introl Logic.eq_refl)Old.
   have Update:=mux_literal_zero 5861%num 5863%num true 5862%num ltac:(cbn[BareTLBValidBindings.BareTLBValidBindings.statements List.In];tauto)(or_intror NoCapture)Hold.
   exact(mux_literal_zero 5708%num 170%num false 5861%num ltac:(cbn[BareTLBValidBindings.BareTLBValidBindings.statements List.In];tauto)(or_introl Logic.eq_refl)Update).
Qed.
End Actual.
(* Base, carry and reset for the valid bit, then the idle data-fault
   induction. No LSU operand or effective-address equation is used. *)
Theorem first_zero choices reset_inputs initial phase inputs states(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states)k:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->Store.acc(BareTLBValidBindings.BareTLBValidBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Init.
 have[state[Root[_ Next]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs initial lo_module_0_ports lo_module_0_stmts(BareTLBValidBindings.BareTLBValidBindings.reg k)1(BareTLBValidBindings.BareTLBValidBindings.clock k)(BareTLBValidBindings.BareTLBValidBindings.decl_prefix k)(BareTLBValidBindings.BareTLBValidBindings.decl_suffix k)Logic.eq_refl(BareTLBValidBindings.BareTLBValidBindings.decl_split k)(BareTLBValidBindings.BareTLBValidBindings.decl_after k)(BareTLBValidBindings.BareTLBValidBindings.pending_frame k)Init.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view(BareTLBValidBindings.BareTLBValidBindings.reg k)1(BareTLBValidBindings.BareTLBValidBindings.clock k)(BareTLBValidBindings.BareTLBValidBindings.decl_prefix k)(BareTLBValidBindings.BareTLBValidBindings.decl_suffix k)state Root(BareTLBValidBindings.BareTLBValidBindings.decl_split k)(BareTLBValidBindings.BareTLBValidBindings.decl_after k)(BareTLBValidBindings.BareTLBValidBindings.pending_frame k).
 by rewrite Carry Next.
Qed.
Lemma next_zero{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k:
 Store.acc 41867%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->Store.acc(BareTLBValidBindings.BareTLBValidBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc(BareTLBValidBindings.BareTLBValidBindings.reg k)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=>SATP Current. have NextZero:=next_payload_zero view k SATP Current.
 have[word[Value Saved]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view(BareTLBValidBindings.BareTLBValidBindings.reg k)1(BareTLBValidBindings.BareTLBValidBindings.clock k)(BareTLBValidBindings.BareTLBValidBindings.decl_prefix k)(BareTLBValidBindings.BareTLBValidBindings.decl_suffix k)(BareTLBValidBindings.BareTLBValidBindings.drive_prefix k)(BareTLBValidBindings.BareTLBValidBindings.drive_suffix k)(BareTLBValidBindings.BareTLBValidBindings.driver k)(BareTLBValidBindings.BareTLBValidBindings.decl_split k)(BareTLBValidBindings.BareTLBValidBindings.drive_split k)(BareTLBValidBindings.BareTLBValidBindings.is_reg k)(BareTLBValidBindings.BareTLBValidBindings.decl_before k)(BareTLBValidBindings.BareTLBValidBindings.decl_after k)(BareTLBValidBindings.BareTLBValidBindings.drive_after k).
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(BareTLBValidBindings.BareTLBValidBindings.driver k)choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody(BareTLBValidBindings.BareTLBValidBindings.reg k))(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)ltac:(destruct k;reflexivity))in Value.
 injection Value as Same. rewrite -Same in Saved.
 have Zero:is_zero(LoCircuit.LoCircuit.value(BareTLBValidBindings.BareTLBValidBindings.driver k)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))=true.
 { unfold BareTLBValidBindings.BareTLBValidBindings.driver. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal. cbn[LoFirrtl.type_of_fexpr].
   destruct(TE.vtyp(BareTLBValidBindings.BareTLBValidBindings.next_node k)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view));case:(is_zero(Store.acc(BareTLBValidBindings.BareTLBValidBindings.reset k)(ActualRegisterLane.ActualRegisterLane.lane_store view)));try reflexivity;
   first[exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ NextZero)|exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext _ _ NextZero)|apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext;reflexivity|apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext;reflexivity]. }
 have Fitted:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit(Fuint 1)_ Zero.
 have Width:size(LoCircuit.LoCircuit.fit(Fuint 1)(LoCircuit.LoCircuit.value(BareTLBValidBindings.BareTLBValidBindings.driver k)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)))= 1 by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Result:=is_zero_zeros Fitted. rewrite Width in Result. exact(Logic.eq_trans Saved Result).
Qed.
Theorem actual_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->forall k,Store.acc(BareTLBValidBindings.BareTLBValidBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false].
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - move=>k. exact(first_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view k Init).
 - have SATP:=IMCExceptionCSRRun.IMCExceptionCSRRun.actual_zero choices reset_sample initial whole Initialize Domain before records Past DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.Satp.
   destruct Link as[cycle older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]in SATP,IH|-*. move=>k.
   have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry v1(BareTLBValidBindings.BareTLBValidBindings.reg k)1(BareTLBValidBindings.BareTLBValidBindings.clock k)(BareTLBValidBindings.BareTLBValidBindings.decl_prefix k)(BareTLBValidBindings.BareTLBValidBindings.decl_suffix k)(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)(BareTLBValidBindings.BareTLBValidBindings.decl_split k)(BareTLBValidBindings.BareTLBValidBindings.decl_after k)(BareTLBValidBindings.BareTLBValidBindings.pending_frame k).
   rewrite Carry. exact(next_zero v0 k SATP(IH k)).
Qed.
Lemma actual_register_width choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->forall lane,size(Store.acc(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg lane)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width lane.
Proof.
 move=>Execution. destruct Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past Link Eval].
 - move=>lane. rewrite(DUTMemoryRequestPipelineInitialFaultClear.DUTMemoryRequestPipelineInitialFaultClear.first_register_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view lane Init)size_zeros. reflexivity.
 - destruct Link as[cycle older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   move=>lane. exact(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)older i0 s0 i1 s1 v0 v1 lane).
Qed.
Theorem actual_idle_fault_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 3 0 /\Store.acc 4302%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false] /\Store.acc 4300%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false].
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - have Mode:=DUTMemoryRequestPipelineInitialFaultClear.DUTMemoryRequestPipelineInitialFaultClear.first_register_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState Init.
   have Load:=DUTMemoryRequestPipelineInitialFaultClear.DUTMemoryRequestPipelineInitialFaultClear.first_register_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault Init.
   have Store:=DUTMemoryRequestPipelineInitialFaultClear.DUTMemoryRequestPipelineInitialFaultClear.first_register_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault Init.
   exact(conj Mode(conj Load Store)).
 - have Need:=actual_register_width choices initial whole before records Past DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.NeedFlush.
   have Out:=actual_register_width choices initial whole before records Past DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.AlreadyOut.
   have Empty:=actual_zero choices reset_sample initial whole Initialize Domain before records Past BareTLBValidBindings.BareTLBValidBindings.DataTLB.
   destruct Link as[cycle older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width]in Need,Out,IH,Empty|-*.
   have[Mode[Load Store]]:=DUTMemoryQueryEmptyIdleStep.DUTMemoryQueryEmptyIdleStep.idle_empty_next v0 Need Out(proj1 IH)ltac:(rewrite Empty;reflexivity).
   have MCarry:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)older i0 s0 i1 s1 v0 v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState.
   have LCarry:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)older i0 s0 i1 s1 v0 v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault.
   have SCarry:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)older i0 s0 i1 s1 v0 v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault.
   exact(conj(Logic.eq_trans MCarry Mode)(conj(Logic.eq_trans LCarry Load)(Logic.eq_trans SCarry Store))).
Qed.
Print Assumptions next_payload_zero.
Print Assumptions actual_zero.
Print Assumptions actual_idle_fault_zero.
End IMCExceptionIdleRun.
