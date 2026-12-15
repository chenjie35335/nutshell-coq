From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFCarryAbsenceControl IBFCarryPCOwnerHistory IBFCarrySameRunPrefix DUTIBFStateInitialization DUTIBFStateBindings.
Module IBFCarryWaitingNonempty.










Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem none_next_state choices k states source:
 IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.history choices k states source ->
 exists root,LoCircuit.LoCircuit.state_at[::]states=Some root /\
 (source=None ->
 Store.acc 51294%num(LoCircuit.LoCircuit.next_registers root)=from_nat 2 0 \/
 Store.acc 51294%num(LoCircuit.LoCircuit.next_registers root)=from_nat 2 1).
Proof.
 move=>History. induction History as[inputs states Init|k previous inputs states source view History IH].
 - have[root[Root[_ Zero]]]:=DUTIBFStateInitialization.DUTIBFStateInitialization.initial_zero choices inputs states Init.
   exists root. split;first exact Root. move=>_. left. exact Zero.
 - have[root[Root Old]]:=IH.
   exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   move=>Absent. unfold IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.advance in Absent.
   case Enabled:(IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(ActualRegisterLane.ActualRegisterLane.lane_store view))in Absent;first discriminate Absent.
   have Before:=Old Absent.
   have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 51294%num 2 46572%num DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix root Root DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after DUTIBFStateInitialization.DUTIBFStateInitialization.pending_frame.
   apply(IBFCarryAbsenceControl.IBFCarryAbsenceControl.nonwaiting_next view);last exact Enabled.
   rewrite Carry. exact Before.
Qed.
Theorem none_current_state choices k previous inputs states source
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.history choices k previous source ->source=None ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 \/
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1.
Proof.
 move=>History Absent. have[root[Root Before]]:=none_next_state choices k previous source History.
 rewrite(ActualRegisterLane.ActualRegisterLane.lane_current_carry view 51294%num 2 46572%num DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix root Root DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after DUTIBFStateInitialization.DUTIBFStateInitialization.pending_frame).
 exact(Before Absent).
Qed.
Theorem waiting_nonempty choices k previous inputs states source
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.history choices k previous source ->
 (Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 \/
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 3) ->
 exists id capture,source=Some(id,capture).
Proof.
 move=>History Waiting. destruct source as[[id capture]|];first by exists id,capture.
 have Nonwaiting:=none_current_state choices k previous inputs states None view History Logic.eq_refl.
 destruct Waiting as[Waiting|Waiting];destruct Nonwaiting as[Nonwaiting|Nonwaiting];
 rewrite Waiting in Nonwaiting;discriminate Nonwaiting.
Qed.
(* No caller nonempty assumption: the real state machine and initialization
   supply a saved source, and the same-run replay supplies its actual ancestor. *)
Theorem actual_waiting_capture choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 (Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 2 2 \/
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 2 3) ->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false] ->
 exists id source capture prior_records distance,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole capture prior_records /\EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices capture=id /\
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole distance capture current /\
 ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices capture)=source /\IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite source=true /\
 Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num source).
Proof.
 move=>Execution Waiting Mask.
 have[carry[History[Value Sources]]]:=IBFCarrySameRunPrefix.IBFCarrySameRunPrefix.actual_waiting_source choices initial whole current records Execution Waiting Mask.
 have[id[source Present]]:=waiting_nonempty choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)carry(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)History Waiting.
 have[capture[prior_records[distance[Past[Cycle[Path[Store Overwrite]]]]]]]:=Sources id source Present.
 exists id,source,capture,prior_records,distance.
 split;first exact Past. split;first exact Cycle. split;first exact Path.
 split;first exact Store. split;first exact Overwrite.
 rewrite Present in Value. exact Value.
Qed.
Print Assumptions actual_waiting_capture.
End IBFCarryWaitingNonempty.
