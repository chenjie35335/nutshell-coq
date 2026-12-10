From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryRequestPipelineControl DUTMemoryRequestPipelineFaultBlocksCapture DUTMemoryRequestPipelineControlTypes DUTLSUPFRoute DUTMemoryArbiterHandshake MemoryQueueStateCarry.
Module DUTMemoryQueryCaptureFaultClear.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac member:=apply DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.member_pending;cbn[DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.statements List.In];tauto.
Ltac typ:=apply DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.wire_type;cbn[DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.wires List.In];tauto.
Let T106:TE.vtyp 106%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3713:TE.vtyp 3713%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3626:TE.vtyp 3626%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineControlTypes.DUTMemoryRequestPipelineControlTypes.node_type;cbn[DUTMemoryRequestPipelineControlTypes.DUTMemoryRequestPipelineControlTypes.targets List.In];tauto. Qed.
Let N3730:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3730%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 106%num)(@Eref VarOrder.T 3713%num))ltac:(member).
Let N3729:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3729%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 3730%num)(@Eref VarOrder.T 3626%num))ltac:(member).
Theorem capture_ready_bit:is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->lsb(Store.acc 3713%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> Active.
 have[SentType Sent]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 3730%num 106%num 3713%num T106 T3713 N3730.
 have[_ Fired]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 3729%num 3730%num 3626%num SentType T3626 N3729.
 have Both:lsb(Store.acc 3730%num(ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 3626%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { case Bit:(lsb(Store.acc 3730%num(ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 3626%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   rewrite Fired Bit in Active. discriminate Active. }
 have /andP[SentBit ModeBit]:=Both.
 rewrite Sent in SentBit.
 change(lsb(Store.acc 106%num(ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 3713%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)in SentBit.
 have /andP[Request Ready]:=SentBit. exact Ready.
Qed.
Theorem capture_fault_fields_clear:is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 3643%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 3642%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Active. have Ready:=capture_ready_bit Active.
 have WL:size(Store.acc 3643%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_3643 view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have WS:size(Store.acc 3642%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_3642 view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[lb Load]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ WL.
 have[sb Store]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ WS.
 split.
 - destruct lb;last exact Load.
   have Block:=DUTMemoryRequestPipelineFaultBlocksCapture.DUTMemoryRequestPipelineFaultBlocksCapture.fault_blocks_ready view(or_introl(or_introl Load)).
   rewrite Block in Ready. discriminate Ready.
 - destruct sb;last exact Store.
   have Block:=DUTMemoryRequestPipelineFaultBlocksCapture.DUTMemoryRequestPipelineFaultBlocksCapture.fault_blocks_ready view(or_introl(or_intror Store)).
   rewrite Block in Ready. discriminate Ready.
Qed.
Theorem capture_no_page_fault:is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Active. have[Load Store]:=capture_fault_fields_clear Active.
 exact(DUTLSUPFRoute.DUTLSUPFRoute.clear_route view Load Store).
Qed.
End Actual.
Print Assumptions capture_fault_fields_clear.
Print Assumptions capture_no_page_fault.
End DUTMemoryQueryCaptureFaultClear.
