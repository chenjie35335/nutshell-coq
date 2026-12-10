From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require LSURawWriteIntentBindings EffectiveWriteIntent EffectiveWriteIntentBindings DUTAddWenFlow.
From NutProof Require LSUWriteIntentFlow DUTLSUFaultRedirect DUTPageFaultSources DUTMisalignmentException.
Module LSURawWriteIntent.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac typ:=apply(EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.field_type view);cbn[EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.fields List.In];tauto.
Ltac member:=apply LSURawWriteIntentBindings.LSURawWriteIntentBindings.control_equation_pending;cbn[LSURawWriteIntentBindings.LSURawWriteIntentBindings.control_equation_statements List.In];tauto.
Theorem lsu_raw_write_clear :
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->
 Store.acc 7963%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 44973%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 41698%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> FU Raw Clear44971 Clear44972 Clear44973.
 have[flush Flush]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 7951%num 7950%num ltac:(member)ltac:(typ).
 have[valid Valid]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 8009%num 7680%num ltac:(member)ltac:(typ).
 have StoreMis:Store.acc 41523%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { have Connection:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41523%num 44971%num 1 ltac:(member)ltac:(typ). by rewrite Connection Clear44971. }
 have LoadMis:Store.acc 41526%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { have Connection:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41526%num 44972%num 1 ltac:(member)ltac:(typ). by rewrite Connection Clear44972. }
 have[csrfix CSR]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 41787%num 42038%num ltac:(member)ltac:(typ).
 have PF:Store.acc 41798%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { have Connection:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41798%num 44973%num 1 ltac:(member)ltac:(typ). by rewrite Connection Clear44973. }
 have Frontier:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(LSUWriteIntentFlow.LSUWriteIntentFlow.frontier flush valid csrfix).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,LSUWriteIntentFlow.LSUWriteIntentFlow.frontier.
   repeat constructor;first[assumption|typ]. }
 have Equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))LSUWriteIntentFlow.LSUWriteIntentFlow.nodes.
 { apply List.Forall_forall. intros st Member.
   have Only:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.node_tags Member.
   have Pending:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
   { apply EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_pending.
     cbn[LSUWriteIntentFlow.LSUWriteIntentFlow.nodes DUTAddWenFlow.dut_add_wen_nodes List.In]in Member.
     cbn[EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_statements List.In];tauto. }
   destruct st;try discriminate Only.
   exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending). }
 exact(proj2(LSUWriteIntentFlow.LSUWriteIntentFlow.from_frontiers choices phase [::] _ _ flush valid csrfix Frontier Equations)).
Qed.
Theorem lsu_raw_write_enabled :
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->
 Store.acc 7963%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 ~DUTLSUFaultRedirect.DUTLSUFaultRedirect.fault(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 41698%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>FU Raw NoFault.
 have [mis1 M1]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 44971%num 45247%num ltac:(member)(DUTMisalignmentException.DUTMisalignmentException.type1 view 44971%num (erefl true)).
 have [mis2 M2]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 44972%num 45248%num ltac:(member)(DUTMisalignmentException.DUTMisalignmentException.type1 view 44972%num (erefl true)).
 have [load_pf[store_pf[Load[Store[PF[LoadVector StoreVector]]]]]]:=DUTPageFaultSources.DUTPageFaultSources.shared_sources view.
 have Clear1:Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { destruct mis1;last exact M1. exfalso. apply NoFault. right. left. exact M1. }
 have Clear2:Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { destruct mis2;last exact M2. exfalso. apply NoFault. right. right. exact M2. }
 have ClearPF:Store.acc 44973%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { case PFBit:(load_pf || store_pf)in PF.
   - exfalso. apply NoFault. left. exact PF.
   - exact PF. }
 exact(lsu_raw_write_clear FU Raw Clear1 Clear2 ClearPF).
Qed.
End Actual.
Print Assumptions lsu_raw_write_clear.
Print Assumptions lsu_raw_write_enabled.
End LSURawWriteIntent.
