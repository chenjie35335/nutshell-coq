From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require ActualFlatEdgeView ActualRegisterLane CSRRegisterSourceKindDecode CSRRegisterSourceKindFault CSRRegisterSourceKindWord DUTRawSourceKinds DUTDecodedInstructionSources DUTClassBitPatternTags.
Module CSRRegisterSourceKindActual.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module D:=CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.
Module F:=CSRRegisterSourceKindFault.CSRRegisterSourceKindFault.
Module W:=CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.
Module R:=DUTRawRegisterSource.DUTRawRegisterSource.
Module S:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.
Definition function_id second : VarOrder.T := if second then 48522%num else 49908%num.
Theorem actual_fault_clear {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) op second :
 List.In op D.operations -> Store.acc (function_id second) (A.lane_store view)=from_nat 7 op ->
 is_zero (Store.acc (DUTClassBitPatternTags.DUTClassBitPatternTags.fault_id second) (A.lane_store view))=true.
Proof.
 move=> Class Function. destruct second.
 - exact (F.actual_clear_1 view op Class Function).
 - exact (F.actual_clear_0 view op Class Function).
Qed.
Theorem actual_class {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) op second :
 List.In op D.operations -> Store.acc (function_id second) (A.lane_store view)=from_nat 7 op ->
 D.pattern op (Store.acc (R.instruction second) (A.lane_store view)) -> S.class_tag second (A.lane_store view)=4.
Proof.
 move=> Class Function Pattern. have Clear:=actual_fault_clear view op second Class Function.
 rewrite /S.class_tag /DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class Clear.
 exact (D.csr_class op _ Class Pattern).
Qed.
Theorem actual_source_fields {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) op second :
 List.In op D.operations -> Store.acc (function_id second) (A.lane_store view)=from_nat 7 op ->
 D.pattern op (Store.acc (R.instruction second) (A.lane_store view)) ->
 DUTRawSourceKinds.DUTRawSourceKinds.kind1 second (A.lane_store view)=false /\
 S.selected1 second (A.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5) (extract 19 15 (R.instruction_word second (A.lane_store view))).
Proof.
 move=> Class Function Pattern.
 exact (W.source_fields op second _ Class Pattern (actual_class view op second Class Function Pattern)).
Qed.
Theorem actual_zero_index {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) op second :
 List.In op D.operations -> Store.acc (function_id second) (A.lane_store view)=from_nat 7 op ->
 D.pattern op (Store.acc (R.instruction second) (A.lane_store view)) ->
 extract 19 15 (R.instruction_word second (A.lane_store view))=zeros 5 ->
 Store.acc (DUTRawSourceKinds.DUTRawSourceKinds.input1 second) (A.lane_store view)=[::false] /\
 S.selected1 second (A.lane_store view)=zeros 5.
Proof.
 move=> Class Function Pattern Zero.
 have [Kind Index]:=W.zero_index op second _ Class Pattern (actual_class view op second Class Function Pattern) Zero.
 have [Input _]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds view second.
 rewrite Kind in Input. exact (conj Input Index).
Qed.
Print Assumptions actual_fault_clear.
Print Assumptions actual_source_fields.
Print Assumptions actual_zero_index.
End CSRRegisterSourceKindActual.
