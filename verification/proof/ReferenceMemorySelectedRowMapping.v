From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require ReferenceMemoryWidthFromMask.
Module ReferenceMemorySelectedRowMapping.
Definition compatible r d :=
 (ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r == ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d) &&
 (ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r == ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d).
Lemma table_complete : all (fun r=>has (compatible r) DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors)
 ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors=true.
Proof. vm_compute. reflexivity. Qed.
Lemma has_witness (A:Type)(test:A->bool)(xs:list A):
 has test xs=true ->exists x,List.In x xs /\ test x=true.
Proof.
 induction xs as [|a xs IH];cbn;intros H;[discriminate H|].
 destruct(test a) eqn:T.
 - exists a. split;[left;reflexivity|exact T].
 - destruct(IH H) as [x [Member Active]]. exists x. split;[right;exact Member|exact Active].
Qed.
Lemma reference_row_has_dut r : List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors ->
 exists d,List.In d DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors /\
 ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d /\
 ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d.
Proof.
 intros RM.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ table_complete RM.
 destruct(has_witness _ _ _ Check) as [d [Member Match]].
 move/andP:Match=>[/eqP Mask /eqP Literal].
 exists d. exact(conj Member(conj Mask Literal)).
Qed.
End ReferenceMemorySelectedRowMapping.
