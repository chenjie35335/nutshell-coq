From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import FixedNutCoreModel RFPortIMC RFPortJoint RFPortIntegerEffects
 RFPortJointCycle RFPortJointDynamic RFPortJointCore RFPortJointExtra
 RFPortJointI RFPortJointWide RFPortALUWord RFPortJointUpperOps RFPortJointImmediateOps
 RFPortLocalStep RFPortLink RFPortJointPCArithmetic.
Module RFJointPCPolicy.
Local Opaque lo_module_0_stmts.
(* This policy has no direct link or AUIPC rule using a current PC
   agreement. They must use the older IBF retirement stream. *)
Definition plain e u w past :=
 RFJointUpperOps.accepts e u w past /\
 RFLocalStep.selected e u <> Some (RFUpper.output RFUpper.AUIPC).
Lemma literals : RFJointDynamic.realizes plain RFIntegerEffects.rules.
Proof.
 move=> old Valid choices init start xs final u w past Init Log Earlier e [Request _].
 exact (RFJointUpperOps.policy _ Valid _ _ _ _ _ _ _ _ Init Log Earlier e Request).
Qed.
Definition base:=RFJoint.union RFJointExtra.combined
 (RFJoint.union RFJointI.accepts (RFJoint.union plain RFJointPCArithmetic.accepts)).
Theorem common : RFJointDynamic.realizes base RFIntegerEffects.rules.
Proof.
 exact (RFJointDynamic.combine _ _ _ RFJointCore.all
   (RFJointDynamic.combine _ _ _ RFJointI.verified
      (RFJointDynamic.combine _ _ _ literals RFJointPCArithmetic.verified))).
Qed.
Definition requests:=RFJoint.union base
 (RFJoint.union RFJointWide.accepts RFJointImmediateOps.accepts).
Theorem policy:RFJointDynamic.realizes requests RFJointImmediateOps.rules.
Proof.
 move=> old Valid choices init start xs final u w past Init Log Earlier e [Basic|[Wide|Immediate]].
 - left. left. exact (common _ Valid _ _ _ _ _ _ _ _ Init Log Earlier e Basic).
 - left. exact (RFJointWide.verified _ Valid _ _ _ _ _ _ _ _ Init Log Earlier e Wide).
 - exact (RFJointImmediateOps.policy _ Valid _ _ _ _ _ _ _ _ Init Log Earlier e Immediate).
Qed.
Print Assumptions policy.
End RFJointPCPolicy.
