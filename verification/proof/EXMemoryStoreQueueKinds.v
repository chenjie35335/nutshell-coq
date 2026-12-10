From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require EXMemoryReportQueueWitness EXMemoryReportJointKinds EXMemoryReportJointFlags.
Module EXMemoryStoreQueueKinds.
Definition is_write(entry:option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture):Prop:=
 exists e,entry=Some e /\EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e=true.
Theorem history_write_labels choices k states tokens stores entry labels:
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices k states tokens stores entry labels ->List.Forall is_write labels.
Proof.
 move=>H. induction H as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry labels before after H IH Evaluate].
 - constructor.
 - apply EXMemoryReportQueueWitness.EXMemoryReportQueueWitness.advance_forall;first exact IH.
   move=>Enqueue.
   have Active:is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false.
   { apply EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.lsb_true_nonzero. exact Enqueue. }
   have Joint:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.history_next choices k older i0 s0 i1 s1 tokens stores entry before after(EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint _ _ _ _ _ _ _ _ H)Evaluate.
   have[e[At Width]]:=EXMemoryReportJointFlags.EXMemoryReportJointFlags.accepted_has_joint_capture MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices k.+1(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 _ _ _ before after Joint Active.
   have Kind:=EXMemoryReportJointKinds.EXMemoryReportJointKinds.accepted_capture_kind MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices k.+1(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 _ _ _ before after Joint Active e At.
   exists e. exact(conj At Kind).
Qed.
Print Assumptions history_write_labels.
End EXMemoryStoreQueueKinds.
