From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import FixedNutCoreModel RFPortIMC RFPortJoint RFPortJointHistory TLBExecution RFPortJointResolvedBase RFPortJointBalancedLoad RFPortJointReadHistory RFPortJointTokenWindow.
From NutFixed Require Import RFPortJointApplications RFPortJointCSROwner RFPortJointCohort RFPortJointRecognized RFPortJointLoadPolicy RFPortJointInterior RFPortJointClearHistory.
From NutFixed Require Import RFPortJointAllLoads RFPortJointLoadCredit RFPortJointRegisterLift.
Module RFJointRegisterHistory.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env LoFormalCircuit.LoFormalCircuit.eval_module.
Definition requests:=RFJointRegisterLift.branch
 (RFJointLoadPolicy.combined RFJointResolvedBase.pc RFJointLoadCredit.request RFJointInterior.csr RFJointHistory.effects).
Lemma embed e u w past:RFJointRegisterLift.direct e u w past -> RFJointResolvedBase.pc e u w past.
Proof.
 move=> [Core|Wide].
 - by left;left;left;left.
 - by left;right;left.
Qed.
Theorem generated choices inputs result :
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 RFJointCohort.source choices RFJointHistory.effects inputs ->
 RFJointCSROwner.owners choices inputs ->
 (forall start,ProtocolRun.initial_run choices inputs start -> RFJointClearHistory.page_ok choices inputs start) ->
 (forall start op,ProtocolRun.initial_run choices inputs start -> RFJointReadHistory.responses choices inputs start op) ->
 RFJointRecognized.command choices inputs requests ->
 RFIMC.nonzero_gprs choices inputs result.
Proof.
 move=> Run Along Source Owners Page Response Policy.
 have Closed:=RFJointRegisterLift.include_registers RFJointResolvedBase.pc RFJointLoadCredit.request
  RFJointInterior.csr RFJointHistory.effects choices inputs embed Policy.
 have Credits:=RFJointLoadCredit.derived RFJointResolvedBase.pc RFJointInterior.csr RFJointHistory.effects
  choices inputs Along Closed.
 exact (RFJointAllLoads.generated _ _ _ Run Along Source Owners Page Response Credits).
Qed.
Print Assumptions generated.
End RFJointRegisterHistory.
