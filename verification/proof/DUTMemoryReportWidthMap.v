From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView DUTMemoryReportWidthCone ValueFlowCertificates ValueFlowTypedTargets.
Module DUTMemoryReportWidthMap.
Definition bits_width (a b:bool) : nat := if b then (if a then 64 else 32) else (if a then 16 else 8).
Definition frontier (a b:bool) : seq (VarOrder.T*(fgtyp*bits)) := [::(101%num,(Fuint 3,[::a;b;false]))].
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_63823;lo_module_0_stmt_63821;lo_module_0_stmt_63819;lo_module_0_stmt_63817;lo_module_0_stmt_63818;lo_module_0_stmt_63820;lo_module_0_stmt_63822;lo_module_0_stmt_63824;lo_module_0_stmt_63842;lo_module_0_stmt_63840;lo_module_0_stmt_63838;lo_module_0_stmt_63836;lo_module_0_stmt_63837;lo_module_0_stmt_63839;lo_module_0_stmt_63841;lo_module_0_stmt_63843].
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma included : List.Forall (fun st=>List.In st DUTMemoryReportWidthCone.DUTMemoryReportWidthCone.statements) nodes.
Proof. unfold nodes. repeat (apply List.Forall_cons;[cbn [DUTMemoryReportWidthCone.DUTMemoryReportWidthCone.statements List.In];tauto|]). constructor. Qed.
Lemma certificate_1851 a b : ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target
 (1851%num) (Fuint 7) (from_nat 7 (bits_width a b))
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier a b) nodes)=true.
Proof. destruct a,b;vm_compute;reflexivity. Qed.
Lemma certificate_1834 a b : ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target
 (1834%num) (Fuint 7) (from_nat 7 (bits_width a b))
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier a b) nodes)=true.
Proof. destruct a,b;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids.
Theorem actual_width_maps {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) a b :
 Store.acc (101%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::a;b;false] ->
 Store.acc (1851%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 7 (bits_width a b) /\
 Store.acc (1834%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 7 (bits_width a b).
Proof.
 move=> Size.
 have Frontiers:ValueFlowCertificates.ValueFlowCertificates.frontier_facts
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (frontier a b).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,frontier.
   constructor; last constructor. split; last exact Size.
   apply DUTMemoryReportWidthCone.DUTMemoryReportWidthCone.wire_type;
   cbn [DUTMemoryReportWidthCone.DUTMemoryReportWidthCone.wires List.In];tauto. }
 have Equations:List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) nodes.
 { apply List.Forall_forall. move=> st Member.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags Member.
   have Included:=(proj1 (List.Forall_forall _ _) included) st Member.
   have Pending:=DUTMemoryReportWidthCone.DUTMemoryReportWidthCone.member_pending _ Included.
   destruct st; try discriminate Tag. exact (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending). }
 split.
 - exact (proj2 (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) Frontiers Equations (certificate_1851 a b))).
 - exact (proj2 (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) Frontiers Equations (certificate_1834 a b))).
Qed.
Print Assumptions actual_width_maps.
End DUTMemoryReportWidthMap.
