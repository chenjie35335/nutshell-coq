From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ALURawWriteIntentBindings EffectiveWriteIntent EffectiveWriteIntentBindings DUTAddWenFlow.
Module ALURawWriteIntent.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac typ:=apply(EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.field_type view);cbn[EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.fields List.In];tauto.
Ltac member:=apply ALURawWriteIntentBindings.ALURawWriteIntentBindings.control_equation_pending;cbn[ALURawWriteIntentBindings.ALURawWriteIntentBindings.control_equation_statements List.In];tauto.
Theorem alu_raw_write_enabled :
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0 ->
 Store.acc 7963%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 41698%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> FU Raw.
 have[flush Flush]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 7951%num 7950%num ltac:(member)ltac:(typ).
 have[valid Valid]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 8009%num 7680%num ltac:(member)ltac:(typ).
 have[storemis StoreMis]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 41523%num 44971%num ltac:(member)ltac:(typ).
 have[loadmis LoadMis]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 41526%num 44972%num ltac:(member)ltac:(typ).
 have[csrfix CSR]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 41787%num 42038%num ltac:(member)ltac:(typ).
 have[pagefault PF]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 41798%num 44973%num ltac:(member)ltac:(typ).
 have Frontier:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(DUTAddWenFlow.dut_add_wen_frontier flush valid storemis loadmis csrfix pagefault).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,DUTAddWenFlow.dut_add_wen_frontier.
   repeat constructor;first[assumption|typ]. }
 have Equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))DUTAddWenFlow.dut_add_wen_nodes.
 { apply List.Forall_forall. intros st Member.
   have Only:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.node_tags Member.
   have Pending:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
   { apply EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_pending.
     cbn[DUTAddWenFlow.dut_add_wen_nodes List.In]in Member.
     cbn[EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_statements List.In];tauto. }
   destruct st;try discriminate Only.
   exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending). }
 exact(proj2(DUTAddWenFlow.dut_add_wen_from_frontiers choices phase [::] _ _ flush valid storemis loadmis csrfix pagefault Frontier Equations)).
Qed.
End Actual.
Print Assumptions alu_raw_write_enabled.
End ALURawWriteIntent.
