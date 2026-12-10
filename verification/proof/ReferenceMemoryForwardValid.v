From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceMemoryForwardValidCore ReferenceMemoryForwardValidAddress ReferenceMemoryForwardValidPartner ReferenceMemoryForwardValidRows ReferenceInstructionNormalization.
Module ReferenceMemoryForwardValid.
Section Edge.
Context {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=ActualRegisterLane.ActualRegisterLane.lane_store view.
Theorem actual_valid_from_mask r write required :
 List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors -> List.In (ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r,required) (ReferenceMemoryForwardValidCore.ReferenceMemoryForwardValidCore.rows write) ->
 is_zero(Store.acc 9772%num store)=false -> ReferenceMemoryForwardValidPartner.ReferenceMemoryForwardValidPartner.legal_rd r store ->
 andB(low 32(Store.acc 14936%num store))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r ->
 ReferenceMemoryForwardValidAddress.ReferenceMemoryForwardValidAddress.required_alignment required store -> is_zero(Store.acc(ReferenceMemoryForwardValidCore.ReferenceMemoryForwardValidCore.valid_id write) store)=false.
Proof.
 move=> Member Row Checker Legal Pattern Aligned.
 have Guard:=ReferenceMemoryForwardValidPartner.ReferenceMemoryForwardValidPartner.actual_class_guard view r Member Legal Pattern.
 apply (ReferenceMemoryForwardValidAddress.ReferenceMemoryForwardValidAddress.actual_valid_from_class view write (ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r) required Row Checker).
 - by rewrite Guard.
 - exact Aligned.
Qed.
Theorem actual_valid_from_instruction r : List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors ->
 is_zero(Store.acc 9772%num store)=false -> ReferenceMemoryForwardValidPartner.ReferenceMemoryForwardValidPartner.legal_rd r store ->
 andB(low 32(Store.acc 14936%num store))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r ->
 ReferenceMemoryForwardValidAddress.ReferenceMemoryForwardValidAddress.required_alignment (ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_alignment r) store ->
 is_zero(Store.acc(ReferenceMemoryForwardValidCore.ReferenceMemoryForwardValidCore.valid_id(ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_write r)) store)=false.
Proof.
 move=> Member Checker Legal Pattern Aligned.
 exact (actual_valid_from_mask r (ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_write r) (ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_alignment r) Member (ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_complete r Member) Checker Legal Pattern Aligned).
Qed.
Theorem actual_valid_from_raw_instruction r :
 List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors ->
 is_zero(Store.acc 9772%num store)=false ->
 ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked store=false ->
 (match ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.partner r with
 | None=>True |Some _=>extract 11 7(Store.acc 9773%num store)<>zeros 5 end) ->
 andB(low 32(Store.acc 9773%num store))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r ->
 ReferenceMemoryForwardValidAddress.ReferenceMemoryForwardValidAddress.required_alignment
 (ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_alignment r) store ->
 is_zero(Store.acc(ReferenceMemoryForwardValidCore.ReferenceMemoryForwardValidCore.valid_id
 (ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_write r)) store)=false.
Proof.
 move=> Member Checker Unblocked Legal Pattern Aligned.
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view.
 change (Store.acc 14936%num store=if is_zero(Store.acc 9772%num store) then zeros 32 else
 if ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked store then from_nat 32 19 else Store.acc 9773%num store) in Decode.
 rewrite Checker Unblocked in Decode.
 apply (actual_valid_from_instruction r Member Checker).
 - unfold ReferenceMemoryForwardValidPartner.ReferenceMemoryForwardValidPartner.legal_rd. by rewrite Decode.
 - by rewrite Decode.
 - exact Aligned.
Qed.
End Edge.
Print Assumptions actual_valid_from_mask.
Print Assumptions actual_valid_from_instruction.
Print Assumptions actual_valid_from_raw_instruction.
End ReferenceMemoryForwardValid.
