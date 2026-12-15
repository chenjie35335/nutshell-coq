From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPrivilegeHoldControl MscratchPrivilegeRegisterBindings MstatusIMCNoExceptionDUTControls RFInitializationBase LoadSynchronizedReceiptExecution IMCNoExceptionExecutionDomain LoRunPrefixSamples ParameterizedRFTransitionCone.
Module IMCPrivilegeReachable.











Definition modes(word:bits):Prop:=word=from_nat 2 0 \/ word=from_nat 2 3.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids TE.vtyp.
Theorem actual_next_modes choices inputs initial current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 modes(Store.acc 41960%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))) ->
 modes(Store.acc 41960%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))).
Proof.
 move=>Init Domain Run Old.
 case Reset:(is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))).
 - have[Trap[MR[SR[UR Rest]]]]:=MstatusIMCNoExceptionDUTControls.MstatusIMCNoExceptionDUTControls.actual_quiet choices inputs initial current records Init Domain Run Reset.
   rewrite(IMPrivilegeHoldControl.IMPrivilegeHoldControl.actual_hold(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Reset Trap MR SR UR).
   destruct Old as[Old|Old];rewrite Old;[left|right];reflexivity.
 - right. exact(IMPrivilegeHoldControl.IMPrivilegeHoldControl.actual_reset(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Reset).
Qed.
Theorem actual_modes choices inputs initial current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 modes(Store.acc 41960%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))).
Proof.
 move=>Init Domain Run.
 induction Run as[reset_inputs samples states view Init0 Eval Prefix0 Trace|before after records Run IH Link Eval].
 - have[root[Root[_ Zero]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs initial lo_module_0_ports lo_module_0_stmts 41960%num 2 41545%num MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_decl_prefix MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_decl_suffix Logic.eq_refl MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_decl_split MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_decl_after MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.pending_frame Init0.
   change(modes(Store.acc 41960%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
   rewrite(ActualRegisterLane.ActualRegisterLane.lane_current_carry view 41960%num 2 41545%num MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_decl_prefix MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_decl_suffix root Root MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_decl_split MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_decl_after MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.pending_frame)Zero.
   left;reflexivity.
 - have Next:=actual_next_modes choices inputs initial before records Init Domain Run IH.
   destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix0 Trace].
   change(modes(Store.acc 41960%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))).
   rewrite(ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 41960%num 2 41545%num MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_decl_prefix MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_decl_split MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_decl_after MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.pending_frame).
   exact Next.
Qed.
Theorem actual_privilege choices inputs initial current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 exists priv,List.In priv[::0;1;3] /\ Store.acc 41960%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 2 priv.
Proof.
 move=>Init Domain Run. have[Zero|Machine]:=actual_modes choices inputs initial current records Init Domain Run.
 - exists 0. split;[by left|exact Zero].
 - exists 3. split;[by right;right;left|exact Machine].
Qed.
Print Assumptions actual_modes.
Print Assumptions actual_privilege.
End IMCPrivilegeReachable.
