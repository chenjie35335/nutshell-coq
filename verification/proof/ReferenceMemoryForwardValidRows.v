From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceMemoryForwardValidCore ReferenceMemoryInstructionRowsBindings.
Module ReferenceMemoryForwardValidRows.
Definition row_write r := ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r \in [::30795%num;30547%num;30298%num;28098%num;27562%num;26844%num;24549%num;23905%num].
Definition row_alignment r : option VarOrder.T :=
 if ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r==32400%num then Some 32486%num else
 if ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r==32041%num then Some 32143%num else
 if ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r==31682%num then Some 31784%num else
 if ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r==31021%num then Some 31123%num else
 if ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r==28704%num then Some 28806%num else
 if ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r==28347%num then Some 28449%num else
 if ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r==30547%num then Some 30587%num else
 if ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r==30298%num then Some 30338%num else
 if ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r==28098%num then Some 28138%num else
 None.
Lemma row_complete r : List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors -> List.In (ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r,row_alignment r) (ReferenceMemoryForwardValidCore.ReferenceMemoryForwardValidCore.rows(row_write r)).
Proof.
 move=> Member. unfold ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors in Member.
 destruct Member as [Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|Empty]]]]]]]]]]]]]]]]]]]; try contradiction; subst r; vm_compute; tauto.
Qed.
Print Assumptions row_complete.
End ReferenceMemoryForwardValidRows.
