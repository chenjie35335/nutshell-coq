From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require ActualFlatEdgeView ActualRegisterLane CSRRegisterSourceKindDecode CSRRegisterSourceKindFault CSRRegisterSourceKindWord DUTRawSourceKinds DUTDecodedInstructionSources DUTClassBitPatternTags.
Module CSRRegisterSourceKindActual.







Definition function_id second : VarOrder.T := if second then 48522%num else 49908%num.
Theorem actual_fault_clear {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op second :
 List.In op NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations -> Store.acc (function_id second) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 op ->
 is_zero (Store.acc (DUTClassBitPatternTags.DUTClassBitPatternTags.fault_id second) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> Class Function. destruct second.
 - exact (NutProof.CSRRegisterSourceKindFault.CSRRegisterSourceKindFault.actual_clear_1 view op Class Function).
 - exact (NutProof.CSRRegisterSourceKindFault.CSRRegisterSourceKindFault.actual_clear_0 view op Class Function).
Qed.
Theorem actual_class {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op second :
 List.In op NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations -> Store.acc (function_id second) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 op ->
 NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op (Store.acc (NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction second) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) -> NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag second (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=4.
Proof.
 move=> Class Function Pattern. have Clear:=actual_fault_clear view op second Class Function.
 rewrite /NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag /DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class Clear.
 exact (NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.csr_class op _ Class Pattern).
Qed.
Theorem actual_source_fields {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op second :
 List.In op NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations -> Store.acc (function_id second) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 op ->
 NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op (Store.acc (NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction second) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 DUTRawSourceKinds.DUTRawSourceKinds.kind1 second (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=false /\
 NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 second (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5) (extract 19 15 (NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word second (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=> Class Function Pattern.
 exact (NutProof.CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.source_fields op second _ Class Pattern (actual_class view op second Class Function Pattern)).
Qed.
Theorem actual_zero_index {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op second :
 List.In op NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations -> Store.acc (function_id second) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 op ->
 NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op (Store.acc (NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction second) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 extract 19 15 (NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word second (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 5 ->
 Store.acc (DUTRawSourceKinds.DUTRawSourceKinds.input1 second) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 second (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5.
Proof.
 move=> Class Function Pattern Zero.
 have [Kind Index]:=NutProof.CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.zero_index op second _ Class Pattern (actual_class view op second Class Function Pattern) Zero.
 have [Input _]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds view second.
 rewrite Kind in Input. exact (conj Input Index).
Qed.
Print Assumptions actual_fault_clear.
Print Assumptions actual_source_fields.
Print Assumptions actual_zero_index.
End CSRRegisterSourceKindActual.
