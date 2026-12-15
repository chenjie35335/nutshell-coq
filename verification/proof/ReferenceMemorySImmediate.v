From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require ReferenceMemorySPayload ReferenceMemorySImmediateSelect ReferenceMemoryAddressStoreDouble ReferenceMemoryAddressStoreArithmetic ReferenceBitwiseImmediateI ReferenceBitwiseImmediatePaths DUTImmediatePayloadFormats.
Module ReferenceMemorySImmediate.










Theorem actual_sd_immediate {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 28098%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active Valid.
 have Alias:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(197,35)23896%num 39351%num 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39351%num Logic.eq_refl).
 have Gate:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(197,34)39351%num 39352%num 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39352%num Logic.eq_refl)Valid.
 rewrite Alias Gate(ReferenceMemorySImmediateSelect.ReferenceMemorySImmediateSelect.selected64 view Active)(ReferenceMemorySPayload.ReferenceMemorySPayload.leaf_39412 view)!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.fit_extension _ (ReferenceMemorySPayload.ReferenceMemorySPayload.payload_width view))(ReferenceMemorySPayload.ReferenceMemorySPayload.payload view Active Valid).
 reflexivity.
Qed.
Theorem actual_pattern_sd_immediate {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 3(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Pattern Valid.
 have Character:=ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.store_valid_characterization view.
 rewrite Valid in Character.
 have /andP[Active Selected]:=esym Character.
 move/negPf:Active=>Active.
 have Ordinary:MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { exists 3. exact(conj(erefl true)Pattern). }
 have Match:andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.double_row)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.double_row.
 { rewrite ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.double_mask ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.double_literal. exact Pattern. }
 have Class:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.double_row ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.double_member Match.
 change(Store.acc 28098%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Class.
 have GC:is_zero(Store.acc 28098%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 exact(actual_sd_immediate view GC Active).
Qed.
Theorem actual_sd_virtual_address {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 3(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 28158%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 9127%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)
 (LoFirrtl.addB_ext(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(LoCircuit.LoCircuit.fit(Fuint 64)(DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))).
Proof. move=>Pattern Valid VMoff. by rewrite(ReferenceMemoryAddressStoreArithmetic.ReferenceMemoryAddressStoreArithmetic.active_double_sum view Pattern Valid VMoff)(actual_pattern_sd_immediate view Pattern Valid). Qed.
Print Assumptions actual_sd_immediate.
Print Assumptions actual_sd_virtual_address.
End ReferenceMemorySImmediate.
