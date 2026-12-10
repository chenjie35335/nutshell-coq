From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require ReferenceMemoryStoreDoubleDataTypes ReferenceMemoryStoreDoubleDataFacts ReferenceMemoryZeroStoreInstruction ReferenceMemoryZeroStoreBindings ReferenceSBDataSelectionBindings ReferenceMemoryForwardValidAlignment ReferenceMemoryForwardValidMask MemoryZeroStoreInstruction ImmediatePayloadNodeSemantics ALUWritebackPipelineContracts.
Module ReferenceMemoryStoreDoubleData.
Definition double_row:=nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 3.
Lemma double_member:List.In double_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors.
Proof. do 3 right;left;reflexivity. Qed.
Lemma double_mask:ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask double_row=MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_mask.
Proof. vm_compute;reflexivity. Qed.
Lemma double_literal:ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal double_row=MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_literal 3.
Proof. vm_compute;reflexivity. Qed.
Local Opaque TE.vtyp LoCircuit.LoCircuit.type_env.
Ltac t64:=apply ReferenceMemoryStoreDoubleDataTypes.ReferenceMemoryStoreDoubleDataTypes.node64;cbn[ReferenceMemoryStoreDoubleDataTypes.ReferenceMemoryStoreDoubleDataTypes.targets64 List.In];tauto.
Ltac t32:=apply ReferenceMemoryStoreDoubleDataTypes.ReferenceMemoryStoreDoubleDataTypes.node32;cbn[ReferenceMemoryStoreDoubleDataTypes.ReferenceMemoryStoreDoubleDataTypes.targets32 List.In];tauto.
Ltac node:=apply ReferenceMemoryStoreDoubleDataTypes.ReferenceMemoryStoreDoubleDataTypes.equation;cbn[ReferenceMemoryStoreDoubleDataTypes.ReferenceMemoryStoreDoubleDataTypes.nodes List.In];tauto.
Ltac wire:=apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto.
Theorem aligned_active_double_data {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 3(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 extract 2 0(Store.acc 37272%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 3 ->
 Store.acc 9123%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Pattern Active Aligned.
 have Ordinary:MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { exists 3. exact(conj(erefl true)Pattern). }
 have Match:andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask double_row)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal double_row.
 { rewrite double_mask double_literal. exact Pattern. }
 have Class:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view double_row double_member Match.
 change(Store.acc 28098%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Class.
 have GC:is_zero(Store.acc 28098%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 have Align:=ReferenceMemoryForwardValidAlignment.ReferenceMemoryForwardValidAlignment.aligned_28138 view Aligned.
 have GA:is_zero(Store.acc 28138%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Align.
 have Compressed:=ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.normal_store_compressed_zero view Ordinary.
 have G27562:is_zero(Store.acc 27562%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(Compressed(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 4)). left;reflexivity. }
 have G26844:is_zero(Store.acc 26844%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(Compressed(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 5)). right;left;reflexivity. }
 have G24549:is_zero(Store.acc 24549%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(Compressed(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 6)). do 2 right;left;reflexivity. }
 have G23905:is_zero(Store.acc 23905%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(Compressed(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 7)). do 3 right;left;reflexivity. }
 have V28340:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)28340%num 22466%num ltac:(t64)ltac:(node).
 have[_ V28137]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)28137%num 28340%num 63 0 ltac:(node).
 rewrite V28340 ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.extract_fit64 in V28137.
 have V28097:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)28097%num 28138%num 28137%num 28096%num true ltac:(t64)ltac:(t64)GA ltac:(node).
 have V27560:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)27560%num 28098%num 28097%num 28096%num true ltac:(t64)ltac:(t64)GC ltac:(node).
 have V26842:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux_tail32 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)26842%num 27562%num 27561%num 27560%num ltac:(t32)ltac:(t64)G27562 ltac:(node).
 have V24547:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)24547%num 26844%num 26843%num 26842%num false ltac:(t64)ltac:(t64)G26844 ltac:(node).
 have V23903:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)23903%num 24549%num 24548%num 24547%num false ltac:(t64)ltac:(t64)G24549 ltac:(node).
 have V14681:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)14681%num 23905%num 23904%num 23903%num false ltac:(t64)ltac:(t64)G23905 ltac:(node).
 have V14542:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)14542%num 9772%num 14681%num 14680%num true ltac:(t64)ltac:(t64)Active ltac:(node).
 have V10269:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)10269%num 14542%num ltac:(t64)ltac:(node).
 have T10051:=ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.wire_type choices phase previous inputs states view 10051%num 64 ltac:(cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.wires List.In];tauto).
 have V10051:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 10051%num 10269%num 64 ltac:(wire)T10051.
 have T9123:=ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.wire_type choices phase previous inputs states view 9123%num 64 ltac:(cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.wires List.In];tauto).
 have V9123:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 9123%num 10051%num 64 ltac:(wire)T9123.
 rewrite V9123 V10051 V10269 V14542 V14681 V23903 V24547 V26842 V27560 V28097 V28137 !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent. reflexivity.
Qed.
Print Assumptions aligned_active_double_data.
End ReferenceMemoryStoreDoubleData.
