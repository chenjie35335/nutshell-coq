From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import FixedNutCoreModel RFPortIMC RFPortJoint RFPortJointHistory
 RFPortJointStrict RFPortJointDynamic RFPortJointActive RFPortJointWindow
 RFPortJointOldState RFPortJointMode RFPortJointLoadCW RFPortJointCSR RFPortJointDispatch RFPortJointPCPolicy.
From NutFixed Require Import RFPortLoadEffects RFPortJointStructured.
From NutFixed Require Import RFPortJointResolvedPC RFPortJointImmediateOps.
Module RFJointResolvedBase.
Local Opaque lo_module_0_stmts.
(* Both the IBF owner trace and the WB cursor route establish link and AUIPC
   against the same architectural rule. Neither is an equality premise. *)
Definition pc:=RFJoint.union RFJointPCPolicy.requests RFJointResolvedPC.accepts.
Lemma pc_policy:RFJointDynamic.realizes pc RFJointImmediateOps.rules.
Proof.
 move=> old Valid choices init start xs final u w past Init Log Prior e [Base|Linked].
 - exact (RFJointPCPolicy.policy old Valid _ _ _ _ _ _ _ _ Init Log Prior e Base).
 - left. left. exact (RFJointResolvedPC.verified old Valid _ _ _ _ _ _ _ _ Init Log Prior e Linked).
Qed.
Definition base:=RFJoint.union pc RFLoads.accepts.
Definition execution:=RFJoint.union base
 (RFJoint.union RFJointLoadCW.loads RFJointCSR.accepts).
Definition requests:=RFJointOldState.guarded
 (RFJointOldState.requests base RFJointLoadCW.loads)
 RFJointHistory.effects.
Lemma policy:RFJointDynamic.realizes execution RFJointHistory.effects.
Proof.
 move=> old Valid choices init start xs final u w past Init Log Prior e Route.
 case:Route=>[[PC|Load]|Other].
 - left. exact (pc_policy old Valid choices init start xs final u w past Init Log Prior e PC).
 - by right;left.
 - exact (RFJointStructured.policy old Valid choices init start xs final u w past Init Log Prior e (or_intror Other)).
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
End RFJointResolvedBase.
