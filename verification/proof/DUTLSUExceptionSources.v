From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane CSRExceptionVectorBindings CSRExceptionVectorMath CSRExceptionPayloadPorts CSRExceptionPayloadPortsBindings DUTMisalignmentException DUTPageFaultExceptionBindings DUTPageFaultSources EffectiveWriteIntent ValueFlowCertificates ValueFlowTypedTargets LSUExceptionSameOwnerClear DUTLSUCSRExceptionInactive.
Module DUTLSUExceptionSources.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Theorem same_owner_exception_sources choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->
 is_zero(Store.acc 43251%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=
 ((is_zero(Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view))&&is_zero(Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))&&
 (is_zero(Store.acc 1055%num(ActualRegisterLane.ActualRegisterLane.lane_store view))&&is_zero(Store.acc 1053%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 move=>History Slot FU.
 have Payload:=LSUExceptionSameOwnerClear.LSUExceptionSameOwnerClear.same_owner_exception_payload_clear choices k states tokens stores previous inputs view owner History Slot FU.
 have Ports:=CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.actual_sources view Payload.
 have[NoWrite[Illegal[Break[CallM[CallS CallU]]]]]:=DUTLSUCSRExceptionInactive.DUTLSUCSRExceptionInactive.lsu_csr_exception_inactive view FU.
 have [p P]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view (44971%num) (45247%num) ltac:(apply CSRExceptionVectorBindings.CSRExceptionVectorBindings.pending;unfold CSRExceptionVectorBindings.CSRExceptionVectorBindings.statements,CSRExceptionVectorBindings.CSRExceptionVectorBindings.nodes;do 45 right;left;reflexivity) (DUTMisalignmentException.DUTMisalignmentException.type1 view (44971%num) (erefl true)).
 have [q Q]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view (44972%num) (45248%num) ltac:(apply CSRExceptionVectorBindings.CSRExceptionVectorBindings.pending;unfold CSRExceptionVectorBindings.CSRExceptionVectorBindings.statements,CSRExceptionVectorBindings.CSRExceptionVectorBindings.nodes;do 46 right;left;reflexivity) (DUTMisalignmentException.DUTMisalignmentException.type1 view (44972%num) (erefl true)).
 have [r [s [LoadPF [StorePF [Combined [LP SP]]]]]]:=DUTPageFaultSources.DUTPageFaultSources.shared_sources view.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(CSRExceptionVectorMath.CSRExceptionVectorMath.frontier p q r s).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,CSRExceptionVectorMath.CSRExceptionVectorMath.frontier.
   constructor.
   - split.
     + exact(CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.field_type view (41514%num) (Fuint 1) ltac:(unfold CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.typed_fields;do 0 right;left;reflexivity)).
     + have V:=Ports 0 (erefl true). cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in V. rewrite V;rewrite ?P ?Q;reflexivity.
   constructor.
   - split.
     + exact(CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.field_type view (41515%num) (Fuint 1) ltac:(unfold CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.typed_fields;do 2 right;left;reflexivity)).
     + have V:=Ports 1 (erefl true). cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in V. rewrite V;rewrite ?P ?Q;reflexivity.
   constructor.
   - split.
     + exact(CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.field_type view (41516%num) (Fuint 1) ltac:(unfold CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.typed_fields;do 4 right;left;reflexivity)).
     + have V:=Ports 2 (erefl true). cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in V. rewrite V;rewrite ?P ?Q;reflexivity.
   constructor.
   - split.
     + exact(CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.field_type view (41517%num) (Fuint 1) ltac:(unfold CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.typed_fields;do 6 right;left;reflexivity)).
     + have V:=Ports 3 (erefl true). cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in V. rewrite V;rewrite ?P ?Q;reflexivity.
   constructor.
   - split.
     + exact(CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.field_type view (41518%num) (Fuint 1) ltac:(unfold CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.typed_fields;do 8 right;left;reflexivity)).
     + have V:=Ports 4 (erefl true). cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in V. rewrite V;rewrite ?P ?Q;reflexivity.
   constructor.
   - split.
     + exact(CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.field_type view (41519%num) (Fuint 1) ltac:(unfold CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.typed_fields;do 10 right;left;reflexivity)).
     + have V:=Ports 5 (erefl true). cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in V. rewrite V;rewrite ?P ?Q;reflexivity.
   constructor.
   - split.
     + exact(CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.field_type view (41520%num) (Fuint 1) ltac:(unfold CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.typed_fields;do 12 right;left;reflexivity)).
     + have V:=Ports 6 (erefl true). cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in V. rewrite V;rewrite ?P ?Q;reflexivity.
   constructor.
   - split.
     + exact(CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.field_type view (41521%num) (Fuint 1) ltac:(unfold CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.typed_fields;do 14 right;left;reflexivity)).
     + have V:=Ports 7 (erefl true). cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in V. rewrite V;rewrite ?P ?Q;reflexivity.
   constructor.
   - split.
     + exact(CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.field_type view (41522%num) (Fuint 1) ltac:(unfold CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.typed_fields;do 16 right;left;reflexivity)).
     + have V:=Ports 8 (erefl true). cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in V. rewrite V;rewrite ?P ?Q;reflexivity.
   constructor.
   - split.
     + exact(CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.field_type view (41524%num) (Fuint 1) ltac:(unfold CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.typed_fields;do 18 right;left;reflexivity)).
     + have V:=Ports 9 (erefl true). cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in V. rewrite V;rewrite ?P ?Q;reflexivity.
   constructor.
   - split.
     + exact(CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.field_type view (41525%num) (Fuint 1) ltac:(unfold CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.typed_fields;do 20 right;left;reflexivity)).
     + have V:=Ports 10 (erefl true). cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in V. rewrite V;rewrite ?P ?Q;reflexivity.
   constructor.
   - split.
     + exact(CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.field_type view (41527%num) (Fuint 1) ltac:(unfold CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.typed_fields;do 22 right;left;reflexivity)).
     + have V:=Ports 11 (erefl true). cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in V. rewrite V;rewrite ?P ?Q;reflexivity.
   constructor.
   - split.
     + exact(CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.field_type view (41528%num) (Fuint 1) ltac:(unfold CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.typed_fields;do 24 right;left;reflexivity)).
     + have V:=Ports 12 (erefl true). cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in V. rewrite V;rewrite ?P ?Q;reflexivity.
   constructor.
   - split.
     + exact(CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.field_type view (41529%num) (Fuint 1) ltac:(unfold CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.typed_fields;do 26 right;left;reflexivity)).
     + have V:=Ports 13 (erefl true). cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in V. rewrite V;rewrite ?P ?Q;reflexivity.
   constructor.
   - split.
     + exact(CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.field_type view (41530%num) (Fuint 1) ltac:(unfold CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.typed_fields;do 28 right;left;reflexivity)).
     + have V:=Ports 14 (erefl true). cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in V. rewrite V;rewrite ?P ?Q;reflexivity.
   constructor.
   - split.
     + exact(CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.field_type view (41531%num) (Fuint 1) ltac:(unfold CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.typed_fields;do 30 right;left;reflexivity)).
     + have V:=Ports 15 (erefl true). cbn [CSRExceptionPayloadPorts.CSRExceptionPayloadPorts.port nth eqn] in V. rewrite V;rewrite ?P ?Q;reflexivity.
   constructor;first exact(conj (DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 CSRExceptionVectorMath.CSRExceptionVectorMath.local_targets CSRExceptionVectorMath.CSRExceptionVectorMath.local_type_certificate (43311%num) ltac:(reflexivity)) Break).
   constructor;first exact(conj (DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 CSRExceptionVectorMath.CSRExceptionVectorMath.local_targets CSRExceptionVectorMath.CSRExceptionVectorMath.local_type_certificate (43301%num) ltac:(reflexivity)) CallM).
   constructor;first exact(conj (DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 CSRExceptionVectorMath.CSRExceptionVectorMath.local_targets CSRExceptionVectorMath.CSRExceptionVectorMath.local_type_certificate (43303%num) ltac:(reflexivity)) CallS).
   constructor;first exact(conj (DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 CSRExceptionVectorMath.CSRExceptionVectorMath.local_targets CSRExceptionVectorMath.CSRExceptionVectorMath.local_type_certificate (43302%num) ltac:(reflexivity)) CallU).
   constructor;first exact(conj (DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 CSRExceptionVectorMath.CSRExceptionVectorMath.local_targets CSRExceptionVectorMath.CSRExceptionVectorMath.local_type_certificate (43310%num) ltac:(reflexivity)) Illegal).
   constructor;first exact(conj (DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.targets1 DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.type_flow1 (43204%num) ltac:(reflexivity)) LP).
   constructor;first exact(conj (DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.targets1 DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.type_flow1 (43202%num) ltac:(reflexivity)) SP).
   constructor. }
 have Equations:List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices (LoFormalExpr.LoFormalExpr.Cycle k) [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)) CSRExceptionVectorBindings.CSRExceptionVectorBindings.nodes.
 { apply List.Forall_forall. move=>st Member.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRExceptionVectorBindings.CSRExceptionVectorBindings.node_tags Member.
   have Pending:=CSRExceptionVectorBindings.CSRExceptionVectorBindings.node_pending st Member.
   destruct st;try discriminate Tag. exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending). }
 have [_ Value]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices (LoFormalExpr.LoFormalExpr.Cycle k) [::] _ _ Front Equations (CSRExceptionVectorMath.CSRExceptionVectorMath.certificate p q r s).
 rewrite Value CSRExceptionVectorMath.CSRExceptionVectorMath.expected_zero P Q LoadPF StorePF !is_zero_singleton. reflexivity.
Qed.
Print Assumptions same_owner_exception_sources.
End DUTLSUExceptionSources.
