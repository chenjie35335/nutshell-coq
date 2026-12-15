From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require ReferenceMemoryStoreDoubleData ReferenceMemoryValidBoolean ReferenceMemoryStoreMaskDisjoint ReferenceMemoryStoreDoubleDataTypes ReferenceMemoryStoreDoubleDataFacts ReferenceMemoryZeroStoreInstruction ReferenceMemoryZeroStoreBindings ReferenceSBDataSelectionBindings ReferenceMemoryForwardValidAlignment ReferenceMemoryForwardValidMask MemoryZeroStoreInstruction ImmediatePayloadNodeSemantics ALUWritebackPipelineContracts.
From NutProof Require ReferenceMemoryStoreDataPad ReferenceMemoryZeroStoreBindings MemoryStoreFormatProjection.
From NutProof Require ReferenceMemoryAddressTypes ReferenceMemoryAddressStoresTypes ReferenceMemoryAddressStoreDouble ReferenceMemoryAddressPorts.
Module ReferenceMemoryAddressStoresBare.




Ltac at64:=first[apply NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64;cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto|apply ReferenceMemoryAddressStoresTypes.ReferenceMemoryAddressStoresTypes.node64;cbn[ReferenceMemoryAddressStoresTypes.ReferenceMemoryAddressStoresTypes.targets64 List.In];tauto].
Theorem active_byte_address {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 0(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 30831%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 9127%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 30832%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Pattern Valid VMoff.
 have Character:=ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.store_valid_characterization view. rewrite Valid in Character. have /andP[Active Selected]:=esym Character. move/negPf:Active=>Active.
 have[Member[Mask Literal]]:=ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptors 0(erefl true).
 have Class:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 0)ltac:(left;reflexivity)ltac:(change(MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 0(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Pattern).
 have GC:is_zero(Store.acc 30795%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 have G30547:is_zero(Store.acc 30547%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 0)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 1)Member).
 - do 1 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G30298:is_zero(Store.acc 30298%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 0)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 2)Member).
 - do 2 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G28098:is_zero(Store.acc 28098%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 0)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 3)Member).
 - do 3 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G27562:is_zero(Store.acc 27562%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 0)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 4)Member).
 - do 4 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G26844:is_zero(Store.acc 26844%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 0)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 5)Member).
 - do 5 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G24549:is_zero(Store.acc 24549%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 0)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 6)Member).
 - do 6 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G23905:is_zero(Store.acc 23905%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 0)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 7)Member).
 - do 7 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have V15116:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)15116%num 9772%num 15118%num 15117%num true ltac:(at64)ltac:(at64)Active(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1192 15116%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (15118%num)) (@Eref VarOrder.T (15117%num))) Logic.eq_refl Logic.eq_refl).
 have V15118:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)15118%num 23905%num 23911%num 23910%num false ltac:(at64)ltac:(at64)G23905(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1191 15118%num (@Emux VarOrder.T (@Eref VarOrder.T (23905%num)) (@Eref VarOrder.T (23911%num)) (@Eref VarOrder.T (23910%num))) Logic.eq_refl Logic.eq_refl).
 have V23910:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)23910%num 24549%num 24554%num 24553%num false ltac:(at64)ltac:(at64)G24549(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1188 23910%num (@Emux VarOrder.T (@Eref VarOrder.T (24549%num)) (@Eref VarOrder.T (24554%num)) (@Eref VarOrder.T (24553%num))) Logic.eq_refl Logic.eq_refl).
 have V24553:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)24553%num 26844%num 26850%num 26849%num false ltac:(at64)ltac:(at64)G26844(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1185 24553%num (@Emux VarOrder.T (@Eref VarOrder.T (26844%num)) (@Eref VarOrder.T (26850%num)) (@Eref VarOrder.T (26849%num))) Logic.eq_refl Logic.eq_refl).
 have V26849:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)26849%num 27562%num 27567%num 27566%num false ltac:(at64)ltac:(at64)G27562(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1182 26849%num (@Emux VarOrder.T (@Eref VarOrder.T (27562%num)) (@Eref VarOrder.T (27567%num)) (@Eref VarOrder.T (27566%num))) Logic.eq_refl Logic.eq_refl).
 have V27566:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)27566%num 28098%num 28104%num 28103%num false ltac:(at64)ltac:(at64)G28098(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1179 27566%num (@Emux VarOrder.T (@Eref VarOrder.T (28098%num)) (@Eref VarOrder.T (28104%num)) (@Eref VarOrder.T (28103%num))) Logic.eq_refl Logic.eq_refl).
 have V28103:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)28103%num 30298%num 30304%num 30303%num false ltac:(at64)ltac:(at64)G30298(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1172 28103%num (@Emux VarOrder.T (@Eref VarOrder.T (30298%num)) (@Eref VarOrder.T (30304%num)) (@Eref VarOrder.T (30303%num))) Logic.eq_refl Logic.eq_refl).
 have V30303:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)30303%num 30547%num 30553%num 30552%num false ltac:(at64)ltac:(at64)G30547(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1165 30303%num (@Emux VarOrder.T (@Eref VarOrder.T (30547%num)) (@Eref VarOrder.T (30553%num)) (@Eref VarOrder.T (30552%num))) Logic.eq_refl Logic.eq_refl).
 have V30552:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)30552%num 30795%num 30796%num 15117%num true ltac:(at64)ltac:(at64)GC(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1158 30552%num (@Emux VarOrder.T (@Eref VarOrder.T (30795%num)) (@Eref VarOrder.T (30796%num)) (@Eref VarOrder.T (15117%num))) Logic.eq_refl Logic.eq_refl).
 have V30796:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)30796%num 30831%num 30833%num 30832%num false ltac:(at64)ltac:(at64)VMoff(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1157 30796%num (@Emux VarOrder.T (@Eref VarOrder.T (30831%num)) (@Eref VarOrder.T (30833%num)) (@Eref VarOrder.T (30832%num))) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceMemoryAddressPorts.ReferenceMemoryAddressPorts.store_port view) V15116  V15118  V23910  V24553  V26849  V27566  V28103  V30303  V30552  V30796 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Theorem active_half_address {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 1(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 30607%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 9127%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 30608%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Pattern Valid VMoff.
 have Character:=ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.store_valid_characterization view. rewrite Valid in Character. have /andP[Active Selected]:=esym Character. move/negPf:Active=>Active.
 have[Member[Mask Literal]]:=ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptors 1(erefl true).
 have Class:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 1)ltac:(do 1 right;left;reflexivity)ltac:(change(MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 1(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Pattern).
 have GC:is_zero(Store.acc 30547%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 have G30795:is_zero(Store.acc 30795%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 1)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 0)Member).
 - left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G30298:is_zero(Store.acc 30298%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 1)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 2)Member).
 - do 2 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G28098:is_zero(Store.acc 28098%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 1)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 3)Member).
 - do 3 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G27562:is_zero(Store.acc 27562%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 1)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 4)Member).
 - do 4 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G26844:is_zero(Store.acc 26844%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 1)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 5)Member).
 - do 5 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G24549:is_zero(Store.acc 24549%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 1)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 6)Member).
 - do 6 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G23905:is_zero(Store.acc 23905%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 1)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 7)Member).
 - do 7 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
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
 rewrite G23905 G24549 G26844 G27562 G28098 G30298 GC G30795 in Selected.
 have GA:is_zero(Store.acc 30587%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { case E:(is_zero(Store.acc 30587%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Selected;first discriminate Selected. exact E. }
 have V15116:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)15116%num 9772%num 15118%num 15117%num true ltac:(at64)ltac:(at64)Active(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1192 15116%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (15118%num)) (@Eref VarOrder.T (15117%num))) Logic.eq_refl Logic.eq_refl).
 have V15118:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)15118%num 23905%num 23911%num 23910%num false ltac:(at64)ltac:(at64)G23905(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1191 15118%num (@Emux VarOrder.T (@Eref VarOrder.T (23905%num)) (@Eref VarOrder.T (23911%num)) (@Eref VarOrder.T (23910%num))) Logic.eq_refl Logic.eq_refl).
 have V23910:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)23910%num 24549%num 24554%num 24553%num false ltac:(at64)ltac:(at64)G24549(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1188 23910%num (@Emux VarOrder.T (@Eref VarOrder.T (24549%num)) (@Eref VarOrder.T (24554%num)) (@Eref VarOrder.T (24553%num))) Logic.eq_refl Logic.eq_refl).
 have V24553:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)24553%num 26844%num 26850%num 26849%num false ltac:(at64)ltac:(at64)G26844(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1185 24553%num (@Emux VarOrder.T (@Eref VarOrder.T (26844%num)) (@Eref VarOrder.T (26850%num)) (@Eref VarOrder.T (26849%num))) Logic.eq_refl Logic.eq_refl).
 have V26849:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)26849%num 27562%num 27567%num 27566%num false ltac:(at64)ltac:(at64)G27562(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1182 26849%num (@Emux VarOrder.T (@Eref VarOrder.T (27562%num)) (@Eref VarOrder.T (27567%num)) (@Eref VarOrder.T (27566%num))) Logic.eq_refl Logic.eq_refl).
 have V27566:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)27566%num 28098%num 28104%num 28103%num false ltac:(at64)ltac:(at64)G28098(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1179 27566%num (@Emux VarOrder.T (@Eref VarOrder.T (28098%num)) (@Eref VarOrder.T (28104%num)) (@Eref VarOrder.T (28103%num))) Logic.eq_refl Logic.eq_refl).
 have V28103:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)28103%num 30298%num 30304%num 30303%num false ltac:(at64)ltac:(at64)G30298(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1172 28103%num (@Emux VarOrder.T (@Eref VarOrder.T (30298%num)) (@Eref VarOrder.T (30304%num)) (@Eref VarOrder.T (30303%num))) Logic.eq_refl Logic.eq_refl).
 have V30303:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)30303%num 30547%num 30553%num 30552%num true ltac:(at64)ltac:(at64)GC(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1165 30303%num (@Emux VarOrder.T (@Eref VarOrder.T (30547%num)) (@Eref VarOrder.T (30553%num)) (@Eref VarOrder.T (30552%num))) Logic.eq_refl Logic.eq_refl).
 have V30553:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)30553%num 30587%num 30590%num 30589%num true ltac:(at64)ltac:(at64)GA(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1164 30553%num (@Emux VarOrder.T (@Eref VarOrder.T (30587%num)) (@Eref VarOrder.T (30590%num)) (@Eref VarOrder.T (30589%num))) Logic.eq_refl Logic.eq_refl).
 have V30590:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)30590%num 30607%num 30609%num 30608%num false ltac:(at64)ltac:(at64)VMoff(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1160 30590%num (@Emux VarOrder.T (@Eref VarOrder.T (30607%num)) (@Eref VarOrder.T (30609%num)) (@Eref VarOrder.T (30608%num))) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceMemoryAddressPorts.ReferenceMemoryAddressPorts.store_port view) V15116  V15118  V23910  V24553  V26849  V27566  V28103  V30303  V30553  V30590 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Theorem active_word_address {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 30358%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 9127%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 30359%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Pattern Valid VMoff.
 have Character:=ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.store_valid_characterization view. rewrite Valid in Character. have /andP[Active Selected]:=esym Character. move/negPf:Active=>Active.
 have[Member[Mask Literal]]:=ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptors 2(erefl true).
 have Class:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 2)ltac:(do 2 right;left;reflexivity)ltac:(change(MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Pattern).
 have GC:is_zero(Store.acc 30298%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 have G30795:is_zero(Store.acc 30795%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 2)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 0)Member).
 - left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G30547:is_zero(Store.acc 30547%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 2)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 1)Member).
 - do 1 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G28098:is_zero(Store.acc 28098%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 2)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 3)Member).
 - do 3 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G27562:is_zero(Store.acc 27562%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 2)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 4)Member).
 - do 4 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G26844:is_zero(Store.acc 26844%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 2)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 5)Member).
 - do 5 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G24549:is_zero(Store.acc 24549%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 2)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 6)Member).
 - do 6 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G23905:is_zero(Store.acc 23905%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 2)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 7)Member).
 - do 7 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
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
 rewrite G23905 G24549 G26844 G27562 G28098 GC G30547 G30795 in Selected.
 have GA:is_zero(Store.acc 30338%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { case E:(is_zero(Store.acc 30338%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Selected;first discriminate Selected. exact E. }
 have V15116:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)15116%num 9772%num 15118%num 15117%num true ltac:(at64)ltac:(at64)Active(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1192 15116%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (15118%num)) (@Eref VarOrder.T (15117%num))) Logic.eq_refl Logic.eq_refl).
 have V15118:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)15118%num 23905%num 23911%num 23910%num false ltac:(at64)ltac:(at64)G23905(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1191 15118%num (@Emux VarOrder.T (@Eref VarOrder.T (23905%num)) (@Eref VarOrder.T (23911%num)) (@Eref VarOrder.T (23910%num))) Logic.eq_refl Logic.eq_refl).
 have V23910:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)23910%num 24549%num 24554%num 24553%num false ltac:(at64)ltac:(at64)G24549(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1188 23910%num (@Emux VarOrder.T (@Eref VarOrder.T (24549%num)) (@Eref VarOrder.T (24554%num)) (@Eref VarOrder.T (24553%num))) Logic.eq_refl Logic.eq_refl).
 have V24553:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)24553%num 26844%num 26850%num 26849%num false ltac:(at64)ltac:(at64)G26844(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1185 24553%num (@Emux VarOrder.T (@Eref VarOrder.T (26844%num)) (@Eref VarOrder.T (26850%num)) (@Eref VarOrder.T (26849%num))) Logic.eq_refl Logic.eq_refl).
 have V26849:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)26849%num 27562%num 27567%num 27566%num false ltac:(at64)ltac:(at64)G27562(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1182 26849%num (@Emux VarOrder.T (@Eref VarOrder.T (27562%num)) (@Eref VarOrder.T (27567%num)) (@Eref VarOrder.T (27566%num))) Logic.eq_refl Logic.eq_refl).
 have V27566:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)27566%num 28098%num 28104%num 28103%num false ltac:(at64)ltac:(at64)G28098(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1179 27566%num (@Emux VarOrder.T (@Eref VarOrder.T (28098%num)) (@Eref VarOrder.T (28104%num)) (@Eref VarOrder.T (28103%num))) Logic.eq_refl Logic.eq_refl).
 have V28103:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)28103%num 30298%num 30304%num 30303%num true ltac:(at64)ltac:(at64)GC(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1172 28103%num (@Emux VarOrder.T (@Eref VarOrder.T (30298%num)) (@Eref VarOrder.T (30304%num)) (@Eref VarOrder.T (30303%num))) Logic.eq_refl Logic.eq_refl).
 have V30304:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)30304%num 30338%num 30341%num 30340%num true ltac:(at64)ltac:(at64)GA(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1171 30304%num (@Emux VarOrder.T (@Eref VarOrder.T (30338%num)) (@Eref VarOrder.T (30341%num)) (@Eref VarOrder.T (30340%num))) Logic.eq_refl Logic.eq_refl).
 have V30341:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.mux64 choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)30341%num 30358%num 30360%num 30359%num false ltac:(at64)ltac:(at64)VMoff(NutProof.ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 1167 30341%num (@Emux VarOrder.T (@Eref VarOrder.T (30358%num)) (@Eref VarOrder.T (30360%num)) (@Eref VarOrder.T (30359%num))) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceMemoryAddressPorts.ReferenceMemoryAddressPorts.store_port view) V15116  V15118  V23910  V24553  V26849  V27566  V28103  V30304  V30341 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Print Assumptions active_byte_address.
Print Assumptions active_half_address.
Print Assumptions active_word_address.
End ReferenceMemoryAddressStoresBare.
