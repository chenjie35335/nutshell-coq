From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import RFPortJointNoDestination RFPortJointKindClass RFPortJointKindInverse CSRPortDecoderTable.
Module RFJointKindCount.
Import RFJointNoDestination RFJointKindInverse RFJointKindClass CSRPortDecoderTable.CSRPortDecoderTable.
Definition active_rows:=filter writing aKind.
Definition immediate_drop:=filter force_zero active_rows.
Definition conditional_drop:=filter normal active_rows.
Definition outstanding:=filter (fun r=> ~~(force_zero r || normal r)) active_rows.
Lemma exact_counts :
 [::size active_rows;size immediate_drop;size conditional_drop;size outstanding]=[::105;10;43;52].
Proof. vm_compute;reflexivity. Qed.
Print Assumptions exact_counts.
End RFJointKindCount.
