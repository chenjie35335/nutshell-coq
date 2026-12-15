From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane DUTDecoderFIFOExecution DUTFrontendPipelineBits DUTFrontendPipelineControl DUTFrontendPipelineControlView DUTFrontendPipelineFields DUTFrontendPipelineHistory DUTFrontendPipelineInputRoute DUTFrontendPipelineStep DUTQueuePointerFacts EXMemoryReportExecutionAncestor EffectiveWriteIntent FrontendBufferReadyBindings FrontendBufferReadyControl FrontendCFConsumeOrder FrontendCFQueueHandshake FrontendDecoderSourceLedger IMCPCJointInvariantDraft ValueFlowCertificates.

Module IMCFrontendBufferOriginConservation.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac typed:=apply FrontendBufferReadyBindings.FrontendBufferReadyBindings.field_type;cbn[FrontendBufferReadyBindings.FrontendBufferReadyBindings.typed_fields List.In];tauto.
Ltac pending:=apply FrontendBufferReadyBindings.FrontendBufferReadyBindings.statement_pending;cbn[FrontendBufferReadyBindings.FrontendBufferReadyBindings.statements List.In];tauto.
Ltac route:=apply DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.reference;cbn[DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.statements DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.typed_fields List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma actual_ready old:
 Store.acc 46314%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::old] ->
 exists down gate,
 Store.acc 47257%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::down&&old] /\
 Store.acc 46489%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[:: ~~old||(down&&old&&gate)].
Proof.
 move=>Old.
 have C0:Store.acc 46484%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 46314%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) by route.
 have C1:Store.acc 48391%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 46484%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) by route.
 have C2:Store.acc 48505%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 48391%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) by route.
 have Valid:Store.acc 48391%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::old] by rewrite C1 C0 Old;destruct old.
 have Valid2:Store.acc 48505%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::old] by rewrite C2 Valid;destruct old.
 have[down Down]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 46404%num 1332%num FrontendCFQueueHandshake.FrontendCFQueueHandshake.ready_pending ltac:(typed).
 have DownRoute:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 48351%num 46404%num 1 ltac:(pending)ltac:(typed).
 have Down2:Store.acc 48351%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::down] by rewrite DownRoute Down;destruct down.
 have[GateType _]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 49977%num (@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 49964%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(pending).
 change(TE.vtyp 49977%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in GateType.
 have[gate Gate]:=EffectiveWriteIntent.EffectiveWriteIntent.node_bit view 49977%num _ ltac:(pending)GateType.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(FrontendBufferReadyControl.FrontendBufferReadyControl.frontier old down gate).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,FrontendBufferReadyControl.FrontendBufferReadyControl.frontier.
   apply List.Forall_cons;[split;[typed|exact Valid]|].
   apply List.Forall_cons;[split;[typed|exact Down2]|].
   apply List.Forall_cons;[split;[typed|exact Valid2]|].
   apply List.Forall_cons;[exact(conj GateType Gate)|constructor]. }
 have Value:=FrontendBufferReadyControl.FrontendBufferReadyControl.actual_value view old down gate Front.
 have Ready0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 48507%num 49926%num 1 ltac:(pending)ltac:(typed).
 have Ready1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46489%num 48507%num 1 ltac:(pending)ltac:(typed).
 have Input:=DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.input_valid view.
 have ConsumeValid:Store.acc 46711%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::old].
 { rewrite(FrontendCFQueueHandshake.FrontendCFQueueHandshake.same_input_valid view)Input Old. by destruct old. }
 have Fire:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 47257%num 46404%num 46711%num down old
 ltac:(apply DUTFrontendPipelineFields.DUTFrontendPipelineFields.statement_pending;cbn[DUTFrontendPipelineFields.DUTFrontendPipelineFields.statements List.In];tauto)
 ltac:(apply DUTFrontendPipelineFields.DUTFrontendPipelineFields.field_type;cbn[DUTFrontendPipelineFields.DUTFrontendPipelineFields.typed_fields List.In];tauto)
 ltac:(apply DUTFrontendPipelineFields.DUTFrontendPipelineFields.field_type;cbn[DUTFrontendPipelineFields.DUTFrontendPipelineFields.typed_fields List.In];tauto) Down ConsumeValid.
 exists down,gate. split;first exact Fire.
 rewrite Ready1 Ready0 Value. by destruct old,down,gate.
Qed.
Theorem actual_conservation k entry
 (facts:DUTQueuePointerFacts.DUTQueuePointerFacts.pointer_facts(ActualRegisterLane.ActualRegisterLane.lane_store view)):
 DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.correspondence(ActualRegisterLane.ActualRegisterLane.lane_store view)entry ->
 is_zero(Store.acc 1343%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 47254%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 (if is_zero(Store.acc 2225%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then[::]else[::entry])++
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.buffered_origins(DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)entry)=
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.buffered_origins entry++
 (if is_zero(Store.acc 47215%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then[::]else[::Some(k,ActualRegisterLane.ActualRegisterLane.lane_store view)]).
Proof.
 move=>[Old Word]Reset Clear.
 have[down[gate[Fire Ready]]]:=actual_ready(DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.occupied entry)Old.
 have[iv[ready[consume[flush[reset[Front ResetWord]]]]]]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.actual_frontier view(DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.occupied entry)Old.
 have ReadyField:=DUTFrontendPipelineStep.DUTFrontendPipelineStep.field_fact _ _ _ 46489%num(Fuint 1)[::ready]Front ltac:(cbn[DUTFrontendPipelineControl.DUTFrontendPipelineControl.frontier List.In];tauto).
 have Capture:=DUTFrontendPipelineControl.DUTFrontendPipelineControl.control_value choices phase[::]_ _ (DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.occupied entry)iv ready consume flush 47215%num(Fuint 1)[::iv&&ready]Front (DUTFrontendPipelineControlView.DUTFrontendPipelineControlView.actual_equations _ _ _ _ _ view)ltac:(cbn[DUTFrontendPipelineControl.DUTFrontendPipelineControl.targets List.In];tauto).
 have ReadyEq:ready= ~~DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.occupied entry||(down&&DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.occupied entry&&gate).
 { rewrite(proj2 ReadyField)in Ready. by injection Ready. }
 have Enqueue:=FrontendCFQueueHandshake.FrontendCFQueueHandshake.actual_fire_equals_enqueue view facts.
 rewrite -Enqueue /DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance Reset Clear Fire (proj2 Capture) ReadyEq !DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.singleton_zero.
 destruct entry as[[id store]|];destruct down,gate,iv;reflexivity.
Qed.
End Actual.
Theorem actual_flow choices initial whole current entry last origins items sources:
 FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.flow choices initial whole current entry last origins items sources ->
 is_zero(Store.acc 1343%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 is_zero(Store.acc 47254%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 (if is_zero(Store.acc 2225%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))then[::]else[::entry])++
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.buffered_origins(DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))entry)=
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.buffered_origins entry++
 (if is_zero(Store.acc 47215%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))then[::]else[::Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current,ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))]).
Proof.
 move=>Flow Reset Clear. have[Frontend Decoder]:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.histories _ _ _ _ _ _ _ _ _ Flow.
 have[History _]:=FrontendCFConsumeOrder.FrontendCFConsumeOrder.flow_facts _ _ _ _ _ _ Frontend.
 have Corr:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.history_correspondence _ _ _ _ History _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
 exact(actual_conservation(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)entry(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.pointer_facts _ _ _ _ _ _ Decoder)Corr Reset Clear).
Qed.
End IMCFrontendBufferOriginConservation.
