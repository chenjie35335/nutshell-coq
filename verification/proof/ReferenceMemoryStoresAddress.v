From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceMemoryAddressStoresBare ReferenceMemoryAddressStoresArithmetic ReferenceMemoryStoreByteImmediate ReferenceMemoryStoreHalfImmediate ReferenceMemoryStoreWordImmediate ReferenceMemorySImmediate.
Module ReferenceMemoryStoresAddress.



Definition vm_gate(size:nat):VarOrder.T:=nth 28158%num[::30831%num;30607%num;30358%num;28158%num]size.
Theorem actual_byte_virtual_address {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 0(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 30831%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 9127%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(LoFirrtl.addB_ext(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(LoCircuit.LoCircuit.fit(Fuint 64)(DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))).
Proof.
 move=>Pattern Valid VMoff.
 have Character:=ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.store_valid_characterization view. rewrite Valid in Character. have /andP[Checker Selected]:=esym Character. move/negPf:Checker=>Checker.
 have Class:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 0)ltac:(left;reflexivity)ltac:(change(MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 0(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Pattern).
 have Active:is_zero(Store.acc 30795%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 by rewrite(ReferenceMemoryAddressStoresBare.ReferenceMemoryAddressStoresBare.active_byte_address view Pattern Valid VMoff)(ReferenceMemoryAddressStoresArithmetic.ReferenceMemoryAddressStoresArithmetic.bare_byte_sum view)!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(ReferenceMemoryStoreByteImmediate.ReferenceMemoryStoreByteImmediate.actual_immediate view Active Checker).
Qed.
Theorem actual_half_virtual_address {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 1(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 30607%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 9127%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(LoFirrtl.addB_ext(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(LoCircuit.LoCircuit.fit(Fuint 64)(DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))).
Proof.
 move=>Pattern Valid VMoff.
 have Character:=ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.store_valid_characterization view. rewrite Valid in Character. have /andP[Checker Selected]:=esym Character. move/negPf:Checker=>Checker.
 have Class:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 1)ltac:(do 1 right;left;reflexivity)ltac:(change(MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 1(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Pattern).
 have Active:is_zero(Store.acc 30547%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 by rewrite(ReferenceMemoryAddressStoresBare.ReferenceMemoryAddressStoresBare.active_half_address view Pattern Valid VMoff)(ReferenceMemoryAddressStoresArithmetic.ReferenceMemoryAddressStoresArithmetic.bare_half_sum view)!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(ReferenceMemoryStoreHalfImmediate.ReferenceMemoryStoreHalfImmediate.actual_immediate view Active Checker).
Qed.
Theorem actual_word_virtual_address {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 30358%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 9127%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(LoFirrtl.addB_ext(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(LoCircuit.LoCircuit.fit(Fuint 64)(DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))).
Proof.
 move=>Pattern Valid VMoff.
 have Character:=ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.store_valid_characterization view. rewrite Valid in Character. have /andP[Checker Selected]:=esym Character. move/negPf:Checker=>Checker.
 have Class:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 2)ltac:(do 2 right;left;reflexivity)ltac:(change(MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Pattern).
 have Active:is_zero(Store.acc 30298%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 by rewrite(ReferenceMemoryAddressStoresBare.ReferenceMemoryAddressStoresBare.active_word_address view Pattern Valid VMoff)(ReferenceMemoryAddressStoresArithmetic.ReferenceMemoryAddressStoresArithmetic.bare_word_sum view)!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(ReferenceMemoryStoreWordImmediate.ReferenceMemoryStoreWordImmediate.actual_immediate view Active Checker).
Qed.
Theorem actual_store_virtual_address {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)size:
 size<4 ->MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern size(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc(vm_gate size)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 9127%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(LoFirrtl.addB_ext(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(LoCircuit.LoCircuit.fit(Fuint 64)(DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))).
Proof.
 case:size=>[|[|[|[|size]]]];move=>Bound Pattern Valid VMoff.
 - exact(actual_byte_virtual_address view Pattern Valid VMoff).
 - exact(actual_half_virtual_address view Pattern Valid VMoff).
 - exact(actual_word_virtual_address view Pattern Valid VMoff).
 - exact(ReferenceMemorySImmediate.ReferenceMemorySImmediate.actual_sd_virtual_address view Pattern Valid VMoff).
 - by rewrite !ltnS ltn0 in Bound.
Qed.
Print Assumptions actual_store_virtual_address.
End ReferenceMemoryStoresAddress.
