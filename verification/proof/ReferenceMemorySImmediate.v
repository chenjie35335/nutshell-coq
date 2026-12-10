From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require ReferenceMemorySPayload ReferenceMemorySImmediateSelect ReferenceMemoryAddressStoreDouble ReferenceMemoryAddressStoreArithmetic ReferenceBitwiseImmediateI ReferenceBitwiseImmediatePaths DUTImmediatePayloadFormats.
Module ReferenceMemorySImmediate.
Module SP:=ReferenceMemorySPayload.ReferenceMemorySPayload.
Module Q:=ReferenceMemorySImmediateSelect.ReferenceMemorySImmediateSelect.
Module I:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.
Module B:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.
Module G:=ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.
Module N:=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Theorem actual_sd_immediate {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc 28098%num(L.lane_store view))=false ->is_zero(Store.acc 9772%num(L.lane_store view))=false ->
 Store.acc 23896%num(L.lane_store view)=N.normal_s(Store.acc 14936%num(L.lane_store view)).
Proof.
 move=>Active Valid.
 have Alias:=I.reference_value view(197,35)23896%num 39351%num 64 Logic.eq_refl Logic.eq_refl(B.type64 view 39351%num Logic.eq_refl).
 have Gate:=I.enabled_value view(197,34)39351%num 39352%num 64 Logic.eq_refl Logic.eq_refl(B.type64 view 39352%num Logic.eq_refl)Valid.
 rewrite Alias Gate(Q.selected64 view Active)(SP.leaf_39412 view)!P.fit_idempotent(I.fit_extension _ (SP.payload_width view))(SP.payload view Active Valid).
 reflexivity.
Qed.
Theorem actual_pattern_sd_immediate {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 3(Store.acc 14936%num(L.lane_store view)) ->
 is_zero(Store.acc 8774%num(L.lane_store view))=false ->
 Store.acc 23896%num(L.lane_store view)=N.normal_s(Store.acc 14936%num(L.lane_store view)).
Proof.
 move=>Pattern Valid.
 have Character:=ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.store_valid_characterization view.
 rewrite Valid in Character.
 have /andP[Active Selected]:=esym Character.
 move/negPf:Active=>Active.
 have Ordinary:MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { exists 3. exact(conj(erefl true)Pattern). }
 have Match:andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask G.double_row)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal G.double_row.
 { rewrite G.double_mask G.double_literal. exact Pattern. }
 have Class:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view G.double_row G.double_member Match.
 change(Store.acc 28098%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Class.
 have GC:is_zero(Store.acc 28098%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 exact(actual_sd_immediate view GC Active).
Qed.
Theorem actual_sd_virtual_address {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 3(Store.acc 14936%num(L.lane_store view)) ->
 is_zero(Store.acc 8774%num(L.lane_store view))=false ->
 is_zero(Store.acc 28158%num(L.lane_store view))=true ->
 Store.acc 9127%num(L.lane_store view)=C.fit(Fuint 64)
 (LoFirrtl.addB_ext(C.fit(Fuint 64)(Store.acc 20102%num(L.lane_store view)))(C.fit(Fuint 64)(N.normal_s(Store.acc 14936%num(L.lane_store view))))).
Proof. move=>Pattern Valid VMoff. by rewrite(ReferenceMemoryAddressStoreArithmetic.ReferenceMemoryAddressStoreArithmetic.active_double_sum view Pattern Valid VMoff)(actual_pattern_sd_immediate view Pattern Valid). Qed.
Print Assumptions actual_sd_immediate.
Print Assumptions actual_sd_virtual_address.
End ReferenceMemorySImmediate.
