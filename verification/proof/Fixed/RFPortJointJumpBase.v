From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import FixedNutCoreModel RFPortIMC RFPortJoint RFPortJointHistory
 RFPortJointStrict RFPortJointDynamic RFPortJointActive RFPortJointWindow
 RFPortJointOldState RFPortJointMode RFPortJointLoadCW RFPortJointCSR RFPortJointDispatch RFPortJointPCPolicy.
From NutFixed Require Import RFPortLoadEffects RFPortJointStructured.
From NutFixed Require Import RFPortJointResolvedPC RFPortJointImmediateOps.
From NutFixed Require Import RFPortJointResolvedBase RFPortJointWide.
From NutFixed Require Import RFPortJointJumpOutput RFPortJointCIBase.
Module RFJointJumpBase.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env LoFormalCircuit.LoFormalCircuit.eval_module.
Definition effects:=RFJoint.union RFJointHistory.effects RFJointJumpOutput.accepts.
Theorem valid:RFJoint.proved effects.
Proof. exact (RFJoint.combine _ _ RFJointHistory.valid RFJointJumpOutput.checked). Qed.
Definition pc:=RFJoint.union (RFJoint.union RFJointResolvedBase.pc RFJointJumpOutput.accepts) RFJointImmediateOps.rules.
Definition base:=RFJoint.union pc RFLoads.accepts.
Definition execution:=RFJoint.union base
 (RFJoint.union RFJointLoadCW.loads RFJointCSR.accepts).
Definition requests:=RFJointOldState.guarded
 (RFJointOldState.requests base RFJointLoadCW.loads)
 effects.
Lemma policy:RFJointDynamic.realizes execution effects.
Proof.
 move=> old Valid choices init start xs final u w past Init Log Prior e Route.
 case:Route=>[[[[Basic|Jump]|Other]|Load]|Rest].
 - left. exact (RFJointCIBase.policy old Valid choices init start xs final u w past Init Log Prior e
    (or_introl (or_introl (or_introl Basic)))).
 - right. exact Jump.
 - left. left. exact Other.
 - left. right. left. exact Load.
 - left. exact (RFJointCIBase.policy old Valid choices init start xs final u w past Init Log Prior e (or_intror Rest)).
Qed.
Theorem generated choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJointOldState.anchors choices inputs effects ->
 RFJointDispatch.single choices inputs requests ->
 RFIMC.nonzero_gprs choices inputs result.
Proof.
 move=> Run Prev Command.
 have Refine:=RFJointOldState.refine_old choices inputs base
        RFJointLoadCW.loads effects Prev.
 have Live:=RFJointWindow.supported _ _ _ _ Refine result
    (RFJointDispatch.supported _ _ _ Command result).
 exact (RFJointStrict.generated _ _ valid policy _ _ _ Run
   (RFJointMode.discharge _ _ _ _ Run (RFJointActive.discharge _ _ _ _ Live))).
Qed.
Print Assumptions generated.
End RFJointJumpBase.
