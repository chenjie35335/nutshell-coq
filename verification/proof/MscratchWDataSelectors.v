From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView MscratchWDataBindings MscratchDataTypes ValueFlowCertificates ValueFlowTypedTargets.
Module MscratchWDataSelectors.
Definition classes := iota 0 8.
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_19278;lo_module_0_stmt_19279;lo_module_0_stmt_19280;lo_module_0_stmt_19281;lo_module_0_stmt_19282;lo_module_0_stmt_19283].
Definition frontier op := [::(41539%num,(Fuint 7,from_nat 7 op))].
Lemma cert_44075 op : List.In op classes ->
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (44075%num) (Fuint 1) [::op==1]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier op) nodes)=true.
Proof.
 cbn [classes iota List.In]. move=> Member.
 repeat destruct Member as [Equal|Member]; try contradiction; subst op; vm_compute; reflexivity.
Qed.
Lemma cert_44074 op : List.In op classes ->
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (44074%num) (Fuint 1) [::op==2]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier op) nodes)=true.
Proof.
 cbn [classes iota List.In]. move=> Member.
 repeat destruct Member as [Equal|Member]; try contradiction; subst op; vm_compute; reflexivity.
Qed.
Lemma cert_44072 op : List.In op classes ->
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (44072%num) (Fuint 1) [::op==3]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier op) nodes)=true.
Proof.
 cbn [classes iota List.In]. move=> Member.
 repeat destruct Member as [Equal|Member]; try contradiction; subst op; vm_compute; reflexivity.
Qed.
Lemma cert_44070 op : List.In op classes ->
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (44070%num) (Fuint 1) [::op==5]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier op) nodes)=true.
Proof.
 cbn [classes iota List.In]. move=> Member.
 repeat destruct Member as [Equal|Member]; try contradiction; subst op; vm_compute; reflexivity.
Qed.
Lemma cert_44068 op : List.In op classes ->
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (44068%num) (Fuint 1) [::op==6]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier op) nodes)=true.
Proof.
 cbn [classes iota List.In]. move=> Member.
 repeat destruct Member as [Equal|Member]; try contradiction; subst op; vm_compute; reflexivity.
Qed.
Lemma cert_44066 op : List.In op classes ->
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (44066%num) (Fuint 1) [::op==7]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier op) nodes)=true.
Proof.
 cbn [classes iota List.In]. move=> Member.
 repeat destruct Member as [Equal|Member]; try contradiction; subst op; vm_compute; reflexivity.
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids.
Lemma equations {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) nodes.
Proof.
 have E44075:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44075%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (41539%num)))
 ltac:(apply MscratchWDataBindings.MscratchWDataBindings.pending; unfold MscratchWDataBindings.MscratchWDataBindings.statements; do 9 right; left; reflexivity).
 have E44074:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44074%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (41539%num)))
 ltac:(apply MscratchWDataBindings.MscratchWDataBindings.pending; unfold MscratchWDataBindings.MscratchWDataBindings.statements; do 10 right; left; reflexivity).
 have E44072:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44072%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (41539%num)))
 ltac:(apply MscratchWDataBindings.MscratchWDataBindings.pending; unfold MscratchWDataBindings.MscratchWDataBindings.statements; do 11 right; left; reflexivity).
 have E44070:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44070%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]) (@Eref VarOrder.T (41539%num)))
 ltac:(apply MscratchWDataBindings.MscratchWDataBindings.pending; unfold MscratchWDataBindings.MscratchWDataBindings.statements; do 12 right; left; reflexivity).
 have E44068:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44068%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; true]) (@Eref VarOrder.T (41539%num)))
 ltac:(apply MscratchWDataBindings.MscratchWDataBindings.pending; unfold MscratchWDataBindings.MscratchWDataBindings.statements; do 13 right; left; reflexivity).
 have E44066:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44066%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; true; true]) (@Eref VarOrder.T (41539%num)))
 ltac:(apply MscratchWDataBindings.MscratchWDataBindings.pending; unfold MscratchWDataBindings.MscratchWDataBindings.statements; do 14 right; left; reflexivity).
unfold nodes.
apply List.Forall_cons; [exact E44075|].
apply List.Forall_cons; [exact E44074|].
apply List.Forall_cons; [exact E44072|].
apply List.Forall_cons; [exact E44070|].
apply List.Forall_cons; [exact E44068|].
apply List.Forall_cons; [exact E44066|].
constructor.
Qed.
Theorem selector_44075 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op :
 List.In op classes ->
 Store.acc (41539%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 7 op ->
 Store.acc (44075%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::op==1].
Proof.
 move=> Class Op.
 have Typ:=MscratchDataTypes.MscratchDataTypes.field_type view (41539%num) (Fuint 7)
 ltac:(unfold MscratchDataTypes.MscratchDataTypes.fields; left; reflexivity).
 have Frontier:ValueFlowCertificates.ValueFlowCertificates.frontier_facts
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (frontier op).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,frontier. constructor; [split;assumption|constructor]. }
 have [_ Value]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound
 _ _ _ _ _ choices phase [::] _ _ Frontier (equations view) (cert_44075 op Class).
 exact Value.
Qed.
Theorem selector_44074 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op :
 List.In op classes ->
 Store.acc (41539%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 7 op ->
 Store.acc (44074%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::op==2].
Proof.
 move=> Class Op.
 have Typ:=MscratchDataTypes.MscratchDataTypes.field_type view (41539%num) (Fuint 7)
 ltac:(unfold MscratchDataTypes.MscratchDataTypes.fields; left; reflexivity).
 have Frontier:ValueFlowCertificates.ValueFlowCertificates.frontier_facts
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (frontier op).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,frontier. constructor; [split;assumption|constructor]. }
 have [_ Value]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound
 _ _ _ _ _ choices phase [::] _ _ Frontier (equations view) (cert_44074 op Class).
 exact Value.
Qed.
Theorem selector_44072 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op :
 List.In op classes ->
 Store.acc (41539%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 7 op ->
 Store.acc (44072%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::op==3].
Proof.
 move=> Class Op.
 have Typ:=MscratchDataTypes.MscratchDataTypes.field_type view (41539%num) (Fuint 7)
 ltac:(unfold MscratchDataTypes.MscratchDataTypes.fields; left; reflexivity).
 have Frontier:ValueFlowCertificates.ValueFlowCertificates.frontier_facts
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (frontier op).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,frontier. constructor; [split;assumption|constructor]. }
 have [_ Value]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound
 _ _ _ _ _ choices phase [::] _ _ Frontier (equations view) (cert_44072 op Class).
 exact Value.
Qed.
Theorem selector_44070 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op :
 List.In op classes ->
 Store.acc (41539%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 7 op ->
 Store.acc (44070%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::op==5].
Proof.
 move=> Class Op.
 have Typ:=MscratchDataTypes.MscratchDataTypes.field_type view (41539%num) (Fuint 7)
 ltac:(unfold MscratchDataTypes.MscratchDataTypes.fields; left; reflexivity).
 have Frontier:ValueFlowCertificates.ValueFlowCertificates.frontier_facts
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (frontier op).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,frontier. constructor; [split;assumption|constructor]. }
 have [_ Value]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound
 _ _ _ _ _ choices phase [::] _ _ Frontier (equations view) (cert_44070 op Class).
 exact Value.
Qed.
Theorem selector_44068 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op :
 List.In op classes ->
 Store.acc (41539%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 7 op ->
 Store.acc (44068%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::op==6].
Proof.
 move=> Class Op.
 have Typ:=MscratchDataTypes.MscratchDataTypes.field_type view (41539%num) (Fuint 7)
 ltac:(unfold MscratchDataTypes.MscratchDataTypes.fields; left; reflexivity).
 have Frontier:ValueFlowCertificates.ValueFlowCertificates.frontier_facts
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (frontier op).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,frontier. constructor; [split;assumption|constructor]. }
 have [_ Value]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound
 _ _ _ _ _ choices phase [::] _ _ Frontier (equations view) (cert_44068 op Class).
 exact Value.
Qed.
Theorem selector_44066 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op :
 List.In op classes ->
 Store.acc (41539%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 7 op ->
 Store.acc (44066%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::op==7].
Proof.
 move=> Class Op.
 have Typ:=MscratchDataTypes.MscratchDataTypes.field_type view (41539%num) (Fuint 7)
 ltac:(unfold MscratchDataTypes.MscratchDataTypes.fields; left; reflexivity).
 have Frontier:ValueFlowCertificates.ValueFlowCertificates.frontier_facts
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (frontier op).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,frontier. constructor; [split;assumption|constructor]. }
 have [_ Value]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound
 _ _ _ _ _ choices phase [::] _ _ Frontier (equations view) (cert_44066 op Class).
 exact Value.
Qed.
Print Assumptions selector_44075.
Print Assumptions selector_44066.
End MscratchWDataSelectors.
