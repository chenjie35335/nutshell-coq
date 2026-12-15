From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require ReferenceMemoryStoreDoubleData ReferenceMemoryValidBoolean ReferenceMemoryStoreMaskDisjoint ReferenceMemoryStoreDoubleDataTypes ReferenceMemoryStoreDoubleDataFacts ReferenceMemoryZeroStoreInstruction ReferenceMemoryZeroStoreBindings ReferenceSBDataSelectionBindings ReferenceMemoryForwardValidAlignment ReferenceMemoryForwardValidMask MemoryZeroStoreInstruction ImmediatePayloadNodeSemantics ALUWritebackPipelineContracts.
From NutProof Require ReferenceMemoryAddressTypes ReferenceMemoryAddressPorts.
From NutProof Require Import OriginalX0Assertion.
Module ReferenceMemoryAddressStoreDouble.



Lemma equation_at {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)n sink body:
 n<size NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.nodes ->nth(@Sskip VarOrder.T)NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.nodes n=(@Snode VarOrder.T sink body) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)sink body.
Proof. move=>Bound Select. apply NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.equation. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T)NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.nodes n Bound). Qed.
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
Theorem active_double_address {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 3(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 28158%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 9127%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 28159%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Pattern Valid VMoff.
 have Character:=ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.store_valid_characterization view.
 rewrite Valid in Character.
 have /andP[Active Selected]:=esym Character.
 move/negPf:Active=>Active.
 have Ordinary:MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { exists 3. exact(conj(erefl true)Pattern). }
 have Match:andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask double_row)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal double_row.
 { rewrite double_mask double_literal. exact Pattern. }
 have Class:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view double_row double_member Match.
 change(Store.acc 28098%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Class.
 have GC:is_zero(Store.acc 28098%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 have Compressed:=ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.normal_store_compressed_zero view Ordinary.
 have G27562:is_zero(Store.acc 27562%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(Compressed(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 4)). left;reflexivity. }
 have G26844:is_zero(Store.acc 26844%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(Compressed(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 5)). right;left;reflexivity. }
 have G24549:is_zero(Store.acc 24549%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(Compressed(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 6)). do 2 right;left;reflexivity. }
 have G23905:is_zero(Store.acc 23905%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(Compressed(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 7)). do 3 right;left;reflexivity. }
 have[DM[DMsk DLit]]:=ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptors 3 (erefl true).
 have G30795:is_zero(Store.acc 30795%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view (ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 3) (nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 0) DM).
   - left;reflexivity.
   - vm_compute;reflexivity.
   - rewrite DMsk DLit. exact Pattern. }
 have G30547:is_zero(Store.acc 30547%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view (ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 3) (nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 1) DM).
   - do 1 right;left;reflexivity.
   - vm_compute;reflexivity.
   - rewrite DMsk DLit. exact Pattern. }
 have G30298:is_zero(Store.acc 30298%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view (ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 3) (nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 2) DM).
   - do 2 right;left;reflexivity.
   - vm_compute;reflexivity.
   - rewrite DMsk DLit. exact Pattern. }
 unfold ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.store_selected,
 ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_14685,
 ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_23938,
 ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_24581,
 ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_26877,
 ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_27594,
 ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_28132,
 ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_28131,
 ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_30332,
 ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_30331,
 ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_30581,
 ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_30580,
 ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_14684 in Selected.
 rewrite G23905 G24549 G26844 G27562 GC G30298 G30547 G30795 in Selected.
 have GA:is_zero(Store.acc 28138%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { case E:(is_zero(Store.acc 28138%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Selected;first discriminate Selected. exact E. }
 have E15116:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)15116%num 9772%num 15118%num 15117%num true
 (NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 15118%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))(NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 15117%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))Active
 (equation_at view 1192 15116%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (15118%num)) (@Eref VarOrder.T (15117%num))) Logic.eq_refl Logic.eq_refl).
 have E15118:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)15118%num 23905%num 23911%num 23910%num false
 (NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 23911%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))(NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 23910%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))G23905
 (equation_at view 1191 15118%num (@Emux VarOrder.T (@Eref VarOrder.T (23905%num)) (@Eref VarOrder.T (23911%num)) (@Eref VarOrder.T (23910%num))) Logic.eq_refl Logic.eq_refl).
 have E23910:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)23910%num 24549%num 24554%num 24553%num false
 (NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 24554%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))(NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 24553%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))G24549
 (equation_at view 1188 23910%num (@Emux VarOrder.T (@Eref VarOrder.T (24549%num)) (@Eref VarOrder.T (24554%num)) (@Eref VarOrder.T (24553%num))) Logic.eq_refl Logic.eq_refl).
 have E24553:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)24553%num 26844%num 26850%num 26849%num false
 (NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 26850%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))(NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 26849%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))G26844
 (equation_at view 1185 24553%num (@Emux VarOrder.T (@Eref VarOrder.T (26844%num)) (@Eref VarOrder.T (26850%num)) (@Eref VarOrder.T (26849%num))) Logic.eq_refl Logic.eq_refl).
 have E26849:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)26849%num 27562%num 27567%num 27566%num false
 (NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 27567%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))(NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 27566%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))G27562
 (equation_at view 1182 26849%num (@Emux VarOrder.T (@Eref VarOrder.T (27562%num)) (@Eref VarOrder.T (27567%num)) (@Eref VarOrder.T (27566%num))) Logic.eq_refl Logic.eq_refl).
 have E27566:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)27566%num 28098%num 28104%num 28103%num true
 (NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 28104%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))(NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 28103%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))GC
 (equation_at view 1179 27566%num (@Emux VarOrder.T (@Eref VarOrder.T (28098%num)) (@Eref VarOrder.T (28104%num)) (@Eref VarOrder.T (28103%num))) Logic.eq_refl Logic.eq_refl).
 have E28104:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)28104%num 28138%num 28141%num 28140%num true
 (NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 28141%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))(NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 28140%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))GA
 (equation_at view 1178 28104%num (@Emux VarOrder.T (@Eref VarOrder.T (28138%num)) (@Eref VarOrder.T (28141%num)) (@Eref VarOrder.T (28140%num))) Logic.eq_refl Logic.eq_refl).
 have E28141:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)28141%num 28158%num 28160%num 28159%num false
 (NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 28160%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))(NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 28159%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto))VMoff
 (equation_at view 1174 28141%num (@Emux VarOrder.T (@Eref VarOrder.T (28158%num)) (@Eref VarOrder.T (28160%num)) (@Eref VarOrder.T (28159%num))) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceMemoryAddressPorts.ReferenceMemoryAddressPorts.store_port view) E15116 E15118 E23910 E24553 E26849 E27566 E28104 E28141 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Print Assumptions active_double_address.
End ReferenceMemoryAddressStoreDouble.
