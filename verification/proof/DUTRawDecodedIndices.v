From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTRawRegisterSource DUTSourceKindTable DUTRVCDecodedRegisters.
Module DUTRawDecodedIndices.
Definition class_tag second store := to_nat (Store.acc (SourceKindTableSemantics.SourceKindTableSemantics.tag_id second) store).
Definition rvc_tag second right store := to_nat (Store.acc (DUTDecoderFieldViews.DUTDecoderFieldViews.tag_id (if second then if right then 3 else 2 else if right then 1 else 0)) store).
Definition selected1 second store := LoCircuit.LoCircuit.fit (Fuint 5)
 (if SourceKindTableSemantics.SourceKindTableSemantics.pc_source (class_tag second store) then zeros 5 else
 if DUTRawRegisterSource.DUTRawRegisterSource.is_compressed second store then DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded (rvc_tag second false store) (DUTRawRegisterSource.DUTRawRegisterSource.instruction_word second store)
 else extract 19 15 (DUTRawRegisterSource.DUTRawRegisterSource.instruction_word second store)).
Definition selected2 second store := LoCircuit.LoCircuit.fit (Fuint 5)
 (if SourceKindTableSemantics.SourceKindTableSemantics.immediate_source (class_tag second store) then zeros 5 else
 if DUTRawRegisterSource.DUTRawRegisterSource.is_compressed second store then DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded (rvc_tag second true store) (DUTRawRegisterSource.DUTRawRegisterSource.instruction_word second store)
 else extract 24 20 (DUTRawRegisterSource.DUTRawRegisterSource.instruction_word second store)).
Theorem actual_selection {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 DUTRawRegisterSource.DUTRawRegisterSource.selected1 second (ActualRegisterLane.ActualRegisterLane.lane_store view)=selected1 second (ActualRegisterLane.ActualRegisterLane.lane_store view) /\
 DUTRawRegisterSource.DUTRawRegisterSource.selected2 second (ActualRegisterLane.ActualRegisterLane.lane_store view)=selected2 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [tag [lui [Bound [Encoding [Lui Outputs]]]]]:=DUTSourceKindTable.DUTSourceKindTable.actual_table view second.
 have Class:class_tag second (ActualRegisterLane.ActualRegisterLane.lane_store view)=tag.
 { unfold class_tag. rewrite Encoding. exact (@to_nat_from_nat_bounded 4 tag Bound). }
 have G1:=Outputs 3 (erefl true). have G2:=Outputs 4 (erefl true).
 have R0:=DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.actual_decoded_register view 0 (erefl true).
 have R1:=DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.actual_decoded_register view 1 (erefl true).
 have R2:=DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.actual_decoded_register view 2 (erefl true).
 have R3:=DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.actual_decoded_register view 3 (erefl true).
 have Gate1:(Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.gate1 second) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::SourceKindTableSemantics.SourceKindTableSemantics.pc_source tag]).
 { destruct second; exact G1. }
 have Gate2:(Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.gate2 second) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~SourceKindTableSemantics.SourceKindTableSemantics.immediate_source tag]).
 { destruct second; exact G2. }
 unfold DUTRawRegisterSource.DUTRawRegisterSource.selected1,DUTRawRegisterSource.DUTRawRegisterSource.selected2,selected1,selected2.
 rewrite Class Gate1 Gate2.
 destruct second.
 - change (Store.acc (48884%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded (rvc_tag true false (ActualRegisterLane.ActualRegisterLane.lane_store view)) (DUTRawRegisterSource.DUTRawRegisterSource.instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) in R2.
   change (Store.acc (48881%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded (rvc_tag true true (ActualRegisterLane.ActualRegisterLane.lane_store view)) (DUTRawRegisterSource.DUTRawRegisterSource.instruction_word true (ActualRegisterLane.ActualRegisterLane.lane_store view))) in R3.
   cbn [DUTRawRegisterSource.DUTRawRegisterSource.compressed1 DUTRawRegisterSource.DUTRawRegisterSource.compressed2]. rewrite R2 R3.
   destruct (SourceKindTableSemantics.SourceKindTableSemantics.pc_source tag),(SourceKindTableSemantics.SourceKindTableSemantics.immediate_source tag); split; reflexivity.
 - change (Store.acc (50269%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded (rvc_tag false false (ActualRegisterLane.ActualRegisterLane.lane_store view)) (DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) in R0.
   change (Store.acc (50266%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded (rvc_tag false true (ActualRegisterLane.ActualRegisterLane.lane_store view)) (DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false (ActualRegisterLane.ActualRegisterLane.lane_store view))) in R1.
   cbn [DUTRawRegisterSource.DUTRawRegisterSource.compressed1 DUTRawRegisterSource.DUTRawRegisterSource.compressed2]. rewrite R0 R1.
   destruct (SourceKindTableSemantics.SourceKindTableSemantics.pc_source tag),(SourceKindTableSemantics.SourceKindTableSemantics.immediate_source tag); split; reflexivity.
Qed.
Print Assumptions actual_selection.
End DUTRawDecodedIndices.
