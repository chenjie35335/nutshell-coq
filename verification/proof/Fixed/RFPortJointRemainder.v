From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From NutFixed Require Import CSRPortPriority CSRPortDecoderTable CSRPortAtomInverse
 RFPortJointKindClass RFPortJointKindCount RFPortJointKindInverse RFPortJointKindBudget
 RFPortJointNoDestination RFPortJointPrimeGuard RFPortJointCompactZero RFPortJointReportClass
 RFPortJointPrimeClass RFPortJointStackClass RFPortJointNotCustom RFPortJointHint.
Module RFJointRemainder.
Import CSRPortPriority.CSRPortPriority CSRPortDecoderTable.CSRPortDecoderTable.
Definition at_index n:=nth (Row 0%num 0%num [::] [::] 0%num [::]) aKind n.
Definition pending:=filter (fun r=>~~ (RFJointPrimeClass.load r || RFJointStackClass.family r ||
 RFJointNotCustom.custom r || RFJointHint.hint r)) RFJointReportClass.rest.
(* Physical row positions in the emitted priority table, not ISA opcodes. *)
Definition positions:=[::21;22;64;73;74;91;93;94;117;118;119;120;121;122].
Lemma catalog : pending=map at_index positions.
Proof. vm_compute;reflexivity. Qed.
Lemma member (P:row->bool) (r:row) xs:
 List.In r xs -> P r -> List.In r (filter P xs).
Proof.
 elim:xs=> [|h t IH];first by [].
 move=> [E|H] OK.
 - subst h. by rewrite /= OK;left.
 - simpl. case:(P h);last exact (IH H OK). right. exact (IH H OK).
Qed.
Local Opaque aKind RFJointPrimeClass.load RFJointStackClass.family RFJointNotCustom.custom
 RFJointHint.hint RFJointCompactZero.known RFJointReportClass.load RFJointKindClass.force_zero
 RFJointNoDestination.normal RFJointPrimeGuard.forced.
Theorem exact_rows r:
 List.In r aKind -> RFJointKindInverse.writing r ->
 CSRPortAtomInverse.CSRPortAtomInverse.leaf_ok r=false -> RFJointNotCustom.custom r=false ->
 RFJointKindClass.force_zero r=false -> RFJointNoDestination.normal r=false ->
 RFJointPrimeGuard.forced r=false -> RFJointCompactZero.known r=false ->
 RFJointReportClass.load r=false -> RFJointPrimeClass.load r=false ->
 RFJointStackClass.family r=false -> RFJointHint.hint r=false ->
 List.In r (map at_index positions).
Proof.
 move=> In W A C Z F P S L K T H. rewrite -catalog.
 apply member;last by rewrite K T C H.
 apply member;last by rewrite S L.
 apply member;last by rewrite A P.
 apply member;last by rewrite Z F.
 exact (member _ _ _ In W).
Qed.
Print Assumptions exact_rows.
End RFJointRemainder.
