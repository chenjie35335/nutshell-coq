From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceStoreByteValid ReferenceRFStandardSources ReferenceMemoryWidthFromMask ActualFlatEdgeView ActualRegisterLane MemoryOrdinaryLoadInstruction ReferenceMemoryLeftRegisterSource ReferenceMemoryForwardValidMask.
Module ReferenceMemoryLoadLeftIndex.
Definition instruction_row size:=nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors(match size with 0=>8|1=>9|2=>10|3=>14|4=>11|5=>12|_=>13 end).
Definition source_row size:=nth(head(ReferenceRFStandardSources.ReferenceRFStandardSources.Branch 0%num 0%num 0%num None 19 15(0,0))(ReferenceRFStandardSources.ReferenceRFStandardSources.rows false))(ReferenceRFStandardSources.ReferenceRFStandardSources.rows false)(match size with 0=>65|1=>64|2=>63|3=>38|4=>62|5=>61|_=>39 end).
Lemma rows size:size<7 ->
 List.In(instruction_row size)ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors /\
 ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.partner(instruction_row size)=None /\
 ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask(instruction_row size)=MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.mask /\
 ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal(instruction_row size)=MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.literal size /\
 List.In(source_row size)(ReferenceRFStandardSources.ReferenceRFStandardSources.rows false) /\
 ReferenceRFStandardSources.ReferenceRFStandardSources.control(source_row size)=ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard(instruction_row size).
Proof.
 do 7(case:size=>[|size];first by move=>_;vm_compute;repeat split;tauto).
 by move=>Bad;rewrite !ltnS ltn0 in Bad.
Qed.
Theorem actual_load_left_source {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.ordinary(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 21679%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>[size[Bound Pattern]]Valid.
 have[Member[Partner[Mask[Literal[SourceMember Guard]]]]]:=rows size Bound.
 have Match:andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask(instruction_row size))=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal(instruction_row size).
 { rewrite Mask Literal. exact Pattern. }
 have Active:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_class_without_partner view(instruction_row size)Member Partner Match.
 have Selected:exists r,List.In r(ReferenceRFStandardSources.ReferenceRFStandardSources.rows false) /\is_zero(Store.acc(ReferenceRFStandardSources.ReferenceRFStandardSources.control r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { exists(source_row size). split;first exact SourceMember. by rewrite Guard Active. }
 exact(ReferenceMemoryLeftRegisterSource.ReferenceMemoryLeftRegisterSource.normal_actual_field view(MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.normal_low_two size _ Bound Pattern)Valid Selected).
Qed.
Print Assumptions actual_load_left_source.
End ReferenceMemoryLoadLeftIndex.
