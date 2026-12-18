From Coq Require Import Bool.
From NutFixed Require Import LSUResponseStateCone.
Module LSUResponseStateCases.
Lemma partial_origin finish enable valid reqready ready reqvalid pf partial a b :
 LSUResponseStateCone.LSUResponseStateCone.next finish enable valid reqready ready reqvalid pf partial a b = 3 ->
 ready = true /\ valid = true /\ partial = true /\ a = false /\ b = true.
Proof.
 destruct finish,enable,valid,reqready,ready,reqvalid,pf,partial,a,b;
 cbn [LSUResponseStateCone.LSUResponseStateCone.next]; intros H;
 try discriminate; repeat split; reflexivity.
Qed.
Print Assumptions partial_origin.
End LSUResponseStateCases.
