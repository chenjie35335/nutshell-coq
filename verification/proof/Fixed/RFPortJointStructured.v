From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import FixedNutCoreModel RFPortIMC RFPortJoint RFPortJointHistory
 RFPortJointStrict RFPortJointDynamic RFPortJointActive RFPortJointWindow
 RFPortJointOldState RFPortJointMode RFPortJointLoadCW RFPortJointCSR RFPortJointDispatch RFPortJointPCPolicy.
Module RFJointStructured.
Local Opaque lo_module_0_stmts.
Definition execution:=RFJoint.union RFJointPCPolicy.requests
 (RFJoint.union RFJointLoadCW.loads RFJointCSR.accepts).
Definition requests:=RFJointOldState.guarded
 (RFJointOldState.requests RFJointPCPolicy.requests RFJointLoadCW.loads)
 RFJointHistory.effects.
Lemma policy:RFJointDynamic.realizes execution RFJointHistory.effects.
Proof.
 exact (RFJointDynamic.join _ _ _ _ RFJointPCPolicy.policy
          (RFJointDynamic.join _ _ _ _ RFJointLoadCW.policy RFJointHistory.csr)).
Qed.
Theorem generated choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJointOldState.anchors choices inputs RFJointHistory.effects ->
 RFJointDispatch.single choices inputs requests ->
 RFIMC.nonzero_gprs choices inputs result.
Proof.
 move=> Run Prev Command.
 have Refine:=RFJointOldState.refine_old choices inputs RFJointPCPolicy.requests
        RFJointLoadCW.loads RFJointHistory.effects Prev.
 have Live:=RFJointWindow.supported _ _ _ _ Refine result
    (RFJointDispatch.supported _ _ _ Command result).
 exact (RFJointStrict.generated _ _ RFJointHistory.valid policy _ _ _ Run
   (RFJointMode.discharge _ _ _ _ Run (RFJointActive.discharge _ _ _ _ Live))).
Qed.
Print Assumptions generated.
End RFJointStructured.
