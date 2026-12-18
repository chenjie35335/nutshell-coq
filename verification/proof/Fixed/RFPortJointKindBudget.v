From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import RFPortJointNoDestination RFPortJointKindClass RFPortJointKindInverse
 RFPortJointKindCount RFPortJointPrimeGuard CSRPortDecoderTable CSRPortAtomInverse.
Module RFJointKindBudget.
Import RFJointKindCount.
Definition remaining := filter (fun r => ~~(CSRPortAtomInverse.CSRPortAtomInverse.leaf_ok r ||
 RFJointPrimeGuard.forced r)) outstanding.
(* Counts concern decoder rows. They are neither disjoint instructions nor
   evidence that any particular row is reachable in a complete execution. *)
Theorem counts :
 [::size active_rows;size immediate_drop;size conditional_drop;size outstanding;
    size (filter CSRPortAtomInverse.CSRPortAtomInverse.leaf_ok outstanding);
    size (filter RFJointPrimeGuard.forced outstanding);size remaining]
 = [::105;10;43;52;13;9;30].
Proof. vm_compute;reflexivity. Qed.
Print Assumptions counts.
End RFJointKindBudget.
