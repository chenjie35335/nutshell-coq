From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import FixedNutCoreModel RFPortIMC RFPortJoint RFPortJointHistory
 RFPortJointStrict RFPortJointDynamic RFPortJointActive RFPortJointWindow
 RFPortJointOldState RFPortJointMode RFPortJointLoadCW RFPortJointCSR RFPortJointDispatch RFPortJointPCPolicy.
From NutFixed Require Import RFPortLoadEffects RFPortJointStructured.
Module RFJointDirect.
(* An already derived load or ISA effect can enter directly, keeping the
   same strict prefix, dispatch protocol and original register assertions. *)
Definition base:=RFJoint.union RFJointPCPolicy.requests RFLoads.accepts.
Definition execution:=RFJoint.union base
 (RFJoint.union RFJointLoadCW.loads RFJointCSR.accepts).
Definition requests:=RFJointOldState.guarded
 (RFJointOldState.requests base RFJointLoadCW.loads)
 RFJointHistory.effects.
Lemma policy:RFJointDynamic.realizes execution RFJointHistory.effects.
Proof.
 move=> old Valid choices init start xs final u w past Init Log Prior e Route.
 have Transfer:=RFJointStructured.policy old Valid choices init start xs final u w past Init Log Prior e.
 case:Route=>[[PC|Load]|Other].
 - apply Transfer. by left.
 - by right;left.
 - apply Transfer. by right.
Qed.
Theorem generated choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJointOldState.anchors choices inputs RFJointHistory.effects ->
 RFJointDispatch.single choices inputs requests ->
 RFIMC.nonzero_gprs choices inputs result.
Proof.
 move=> Run Prev Command.
 have Refine:=RFJointOldState.refine_old choices inputs base
        RFJointLoadCW.loads RFJointHistory.effects Prev.
 have Live:=RFJointWindow.supported _ _ _ _ Refine result
    (RFJointDispatch.supported _ _ _ Command result).
 exact (RFJointStrict.generated _ _ RFJointHistory.valid policy _ _ _ Run
   (RFJointMode.discharge _ _ _ _ Run (RFJointActive.discharge _ _ _ _ Live))).
Qed.
Print Assumptions generated.
End RFJointDirect.
