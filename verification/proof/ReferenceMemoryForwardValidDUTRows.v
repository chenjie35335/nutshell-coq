From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require ReferenceMemoryForwardValidRows ReferenceMemorySelectedKind.
Module ReferenceMemoryForwardValidDUTRows.
Definition compatible d r :=
 (ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d == ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r) &&
 (ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d == ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r) &&
 (ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_write r == ReferenceMemorySelectedKind.ReferenceMemorySelectedKind.store_kind d).
Lemma table_complete : all (fun d=>has (compatible d) ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors) DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors=true.
Proof. vm_compute. reflexivity. Qed.
Theorem dut_row_has_reference d : List.In d DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors ->
 exists r, List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors /\
 ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r /\
 ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r /\
 ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_write r=ReferenceMemorySelectedKind.ReferenceMemorySelectedKind.store_kind d.
Proof.
 move=> Member.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ table_complete Member.
 destruct(ReferenceMemorySelectedRowMapping.ReferenceMemorySelectedRowMapping.has_witness _ _ _ Check) as [r [RM Match]].
 move/andP:Match=>[/andP[/eqP Mask /eqP Literal] /eqP Kind].
 exists r. exact(conj RM(conj Mask(conj Literal Kind))).
Qed.
Print Assumptions dut_row_has_reference.
End ReferenceMemoryForwardValidDUTRows.
