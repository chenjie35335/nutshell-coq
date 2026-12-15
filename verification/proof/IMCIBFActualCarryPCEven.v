From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ActualFlatEdgeView ActualRegisterLane DUTFrontendPipelineBits DUTIBFAlignedWords DUTIBFControlFields DUTIBFIdleSelection EXMemoryReportExecutionAncestor IBFCarryPCBindings IBFCarryPCInputValid IBFCarryPCOwnerHistory IBFEffectiveSixPCSource IBFExtraTwoInverseStep IBFIdleOddNoValid IBFWait2ProducerGuardInverse LoadSynchronizedReceiptExecution ParameterizedRFTransitionCone RFInitializationBase ReferenceImmediateMuxSemantics ValueFlowCertificates.

Module IMCIBFActualCarryPCEven.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids TE.vtyp.
Lemma overwrite_mask{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(ActualRegisterLane.ActualRegisterLane.lane_store view)=true ->Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Write.
 have[mask Mask]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 46488%num 46487%num
 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)
 ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 destruct mask;last exact Mask.
 have[_ Guard]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 51334%num _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,100)51334%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 46488%num)(@Econst VarOrder.T(Fuint 1)[::false]))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard.
 rewrite(DUTIBFControlFields.DUTIBFControlFields.field_type view 46488%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))Mask in Guard.
 change(Store.acc 51334%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Guard.
 rewrite/IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite Guard in Write. discriminate Write.
Qed.
Theorem actual_overwrite_even choices initial whole producer records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole producer records ->IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer))=true ->
 lsb(Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)))=false.
Proof.
 move=>Run Write.
 have Active:=IBFCarryPCInputValid.IBFCarryPCInputValid.overwrite_requires_input(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)Write.
 have[input Input]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)46570%num 46569%num
 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)
 ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have Input0:Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer))=[::true].
 { rewrite Input in Active. destruct input;[exact Input|discriminate Active]. }
 clear Input. rename Input0 into Input.
 have Mask:=overwrite_mask(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)Write.
 have SW:=IBFExtraTwoInverseStep.IBFExtraTwoInverseStep.state_size choices initial whole producer records Run.
 have StateShape:exists s0 s1,Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer))=[::s0;s1].
 { destruct(Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)))as[|s0[|s1[|s2 rest]]];cbn in SW;try discriminate SW. exists s0,s1. reflexivity. }
 destruct StateShape as[s0[s1 State]].
 have ET:=DUTIBFAlignedWords.DUTIBFAlignedWords.field_type(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)51406%num(Fuint 3)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto).
 have EW:=IBFExtraTwoInverseStep.IBFExtraTwoInverseStep.node_size(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)51406%num _(75,115)3 Logic.eq_refl Logic.eq_refl ET.
 have EffectiveShape:exists e0 e1 e2,Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer))=[::e0;e1;e2].
 { destruct(Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)))as[|e0[|e1[|e2[|e3 rest]]]];cbn in EW;try discriminate EW. exists e0,e1,e2. reflexivity. }
 destruct EffectiveShape as[e0[e1[e2 Effective]]].
 have[RT _]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)(76,7)51324%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 51527%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))Logic.eq_refl Logic.eq_refl.
 change(TE.vtyp 51324%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer))=Fuint 1)in RT.
 have RW:=IBFExtraTwoInverseStep.IBFExtraTwoInverseStep.node_size(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)51324%num _(76,7)1 Logic.eq_refl Logic.eq_refl RT.
 have[r RVC]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ RW.
 have Branch:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)46500%num 46499%num 4 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have BW:size(Store.acc 46500%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)))=4 by rewrite Branch ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[b0[b1[b2[b3 BranchWord]]]]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_four _ BW.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer))(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer))(IBFWait2ProducerGuardInverse.IBFWait2ProducerGuardInverse.frontier s0 s1 e0 e1 e2 r b0 b1 b2 b3).
 { unfold IBFWait2ProducerGuardInverse.IBFWait2ProducerGuardInverse.frontier.
   constructor;first exact(conj(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer))State).
   constructor;first exact(conj ET Effective). constructor;first exact(conj RT RVC).
   constructor;first exact(conj(DUTIBFControlFields.DUTIBFControlFields.field_type(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)46500%num(Fuint 4)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))BranchWord).
   constructor;first exact(conj(DUTIBFControlFields.DUTIBFControlFields.field_type(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)46570%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))Input).
   constructor;first exact(conj(DUTIBFControlFields.DUTIBFControlFields.field_type(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)46488%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))Mask). constructor. }
 have Allowed:=IBFWait2ProducerGuardInverse.IBFWait2ProducerGuardInverse.actual_allowed(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)s0 s1 e0 e1 e2 r b0 b1 b2 b3 Front Write.
 have/andP[/andP[Low Offset]Ordinary]:=Allowed.
 have S1:s1=false by destruct s1;first discriminate Low.
 have R:r=false by destruct r;first discriminate Ordinary.
 subst s1 r. move/eqP:Offset=>Offset.
 have State0:Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer))=from_nat 2(if s0 then 1 else 0) by rewrite State;destruct s0.
 have Offset0:Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer))=from_nat 3 6 by rewrite Effective Offset.
 rewrite(IBFEffectiveSixPCSource.IBFEffectiveSixPCSource.actual_pc(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)s0 State0 Offset0 Mask). reflexivity.
Qed.
Lemma lsb_fit39 word:lsb(LoCircuit.LoCircuit.fit(Fuint 39)word)=lsb word.
Proof. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. by destruct word. Qed.
Theorem actual_saved_even choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->lsb(Store.acc 51288%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false.
Proof.
 move=>Run. induction Run as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Run IH Link Eval].
 - have[root[Root[_ Zero]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs initial lo_module_0_ports lo_module_0_stmts 51288%num 39 46572%num IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_prefix IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_suffix Logic.eq_refl IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_split IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_after IBFCarryPCBindings.IBFCarryPCBindings.pc_pending_frame Init.
   change(lsb(Store.acc 51288%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false).
   by rewrite(ActualRegisterLane.ActualRegisterLane.lane_current_carry view 51288%num 39 46572%num IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_prefix IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_suffix root Root IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_split IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_after IBFCarryPCBindings.IBFCarryPCBindings.pc_pending_frame)Zero.
 - have Written:IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=true ->lsb(Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false by apply(actual_overwrite_even choices initial whole before records Run).
   destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
   change(lsb(Store.acc 51288%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))=false).
   rewrite(ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 51288%num 39 46572%num IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_prefix IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_split IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_after IBFCarryPCBindings.IBFCarryPCBindings.pc_pending_frame)(IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.actual_next v0)lsb_fit39.
   case Write:(IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(ActualRegisterLane.ActualRegisterLane.lane_store v0));[exact(Written Write)|exact IH].
Qed.
Print Assumptions actual_saved_even.
End IMCIBFActualCarryPCEven.
