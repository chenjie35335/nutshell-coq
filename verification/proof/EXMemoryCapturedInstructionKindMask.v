From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require DUTMemoryFunctionSelectedKind UIntLowMask.
Module EXMemoryCapturedInstructionKindMask.
Definition atomic_mask := from_nat 32 127.
Definition atomic_literal := from_nat 32 47.
Lemma atomic_disjoint_table : all(fun d=>
 andB(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d)atomic_mask !=
 andB atomic_literal(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d))
 DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors=true.
Proof. vm_compute. reflexivity. Qed.
Lemma atomic_low_match word : low 7 word=from_nat 7 47 ->
 low 32(andB(low 32 word)atomic_mask)=atomic_literal.
Proof.
 intros Opcode.
 have Mask:atomic_mask=zext 25(ones 7) by vm_compute;reflexivity.
 have Product:=UIntLowMask.UIntLowMask.padded_mask_low 25(ones 7)(low 32 word).
 rewrite size_ones in Product.
 rewrite Mask Product(low_low _ (erefl true:7<=32))Opcode.
 reflexivity.
Qed.
Theorem matched_non_atomic d word :
 List.In d DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors ->
 andB(low 32 word)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d ->
 low 7 word<>from_nat 7 47.
Proof.
 intros Member Match Opcode.
 have Different:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ atomic_disjoint_table Member.
 have Selected:ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d ==
 low 32(andB(low 32 word)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d)).
 { apply/eqP. by rewrite Match(DUTMemoryFunctionSelectedKind.DUTMemoryFunctionSelectedKind.literal_low d Member). }
 have Forbidden:=DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 32(low 32 word)
 (ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d)atomic_mask
 (ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d)atomic_literal
 (DUTMemoryFunctionSelectedKind.DUTMemoryFunctionSelectedKind.mask_size d Member)(size_from_nat 32 127)Different Selected.
 rewrite(atomic_low_match word Opcode)eqxx in Forbidden. discriminate Forbidden.
Qed.
Print Assumptions matched_non_atomic.
End EXMemoryCapturedInstructionKindMask.
