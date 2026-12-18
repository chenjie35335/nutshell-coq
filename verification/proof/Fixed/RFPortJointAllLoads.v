From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import FixedNutCoreModel RFPortIMC RFPortJoint RFPortJointHistory TLBExecution RFPortJointResolvedBase RFPortJointBalancedLoad RFPortJointReadHistory RFPortJointTokenWindow.
From NutFixed Require Import RFPortJointApplications RFPortJointCSROwner RFPortJointCohort RFPortJointRecognized RFPortJointLoadPolicy RFPortJointInterior RFPortJointClearHistory.
Module RFJointAllLoads.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env LoFormalCircuit.LoFormalCircuit.eval_module.
Definition requests:=RFJointLoadPolicy.combined RFJointResolvedBase.pc RFJointBalancedLoad.load RFJointInterior.csr RFJointHistory.effects.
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
 have [Plain Prior]:=RFJointCohort.previous _ _ _ _ Run Along RFJointHistory.valid Source.
 have Ledger:=RFJointBalancedLoad.reduce RFJointResolvedBase.pc RFJointInterior.csr RFJointHistory.effects
               choices inputs result Run Along RFJointHistory.valid Page Response Policy.
 have Route:=RFJointApplications.reduce RFJointResolvedBase.base RFJointHistory.effects
               choices inputs result Run Along Owners Prior Ledger.
 exact (RFJointResolvedBase.generated _ _ _ Run Plain Route).
Qed.
Print Assumptions generated.
End RFJointAllLoads.
