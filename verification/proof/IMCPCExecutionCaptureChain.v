From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualRegisterLane EXMemoryReportExecutionAncestor IMCCaptureControlFacts IMCPCActualCausalRoutes IMCPCJointInvariantDraft IMCPCJointSchema IMCPCReceiptCausalProvenance LoadSynchronizedReceiptExecution.

Module IMCPCExecutionCaptureChain.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.

Theorem capture_append choices initial whole before after records expected cells oldcursor newcursor debts newdebts:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) ->
 low 39(Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=low 39 oldcursor ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole before)expected cells oldcursor debts ->
 let captured:=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Buffered debts in
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole after)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction captured)[::]newcursor newdebts ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole after)expected(cells++[::captured])newcursor newdebts.
Proof.
 move=>Run Capture PC Chain /= TailNext.
 elim:cells expected Chain=>[|c rest IH]expected /=.
 - move=>[Equal|[[cause[Member[Bad Explains]]]|Blocked]].
   + split;last exact TailNext. left. change(low 39(Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=low 39 expected). by rewrite PC -Equal.
   + split;last exact TailNext. right. exists cause. split;first exact Member. split;first exact Bad.
     exact(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.capture_transfer choices initial whole before records expected oldcursor cause IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Buffered debts Explains Run Capture PC).
   + exfalso. exact(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.blocked_no_capture choices initial whole before records expected oldcursor Blocked Run Capture).
 - move=>[Head Tail]. split;first exact Head. exact(IH _ Tail).
Qed.
End IMCPCExecutionCaptureChain.
