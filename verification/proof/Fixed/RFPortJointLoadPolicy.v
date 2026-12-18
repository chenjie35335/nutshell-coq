From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import FixedNutCoreModel RFPortJoint RFPortJointMode RFPortJointStrict
 RFPortJointDispatch RFPortJointLoadCW RFPortJointLoadDispatch.
Module RFJointLoadPolicy.
Local Opaque lo_module_0_stmts.
Definition combined base loads rest effects:=RFJointMode.guarded
 (RFJointStrict.conditional (RFJoint.union base (RFJoint.union loads rest)) effects).
Theorem reduce base rest effects choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJointDispatch.single choices inputs (combined base RFJointLoadDispatch.request rest effects) ->
 RFJointDispatch.single choices inputs (combined base RFJointLoadCW.loads rest effects).
Proof.
 move=> Run Ledger start xs states u w x older tail Init Seq Log Valid Fire Own EX.
 have [f [Common Route]]:=Ledger _ _ _ _ _ _ _ _ Init Seq Log Valid Fire Own EX.
 exists f. split;first exact Common.
 move=> lane In Index Hit Mode Prior.
 have [A|[B|C]]:=Route lane In Index Hit Mode Prior.
 - by left.
 - right. left. exact (RFJointLoadDispatch.verified choices inputs result start xs states u w x older tail lane
      Run Init Seq Log Fire Own Hit B).
 - by right;right.
Qed.
Print Assumptions reduce.
End RFJointLoadPolicy.
