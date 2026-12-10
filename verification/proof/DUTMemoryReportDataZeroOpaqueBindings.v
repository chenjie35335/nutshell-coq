From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel FastLoSegments NutCoreSegmentCertificates ReferenceAddPathTypeMembers OriginalX0Assertion ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require Import TypeFlowCertificates.
From NutProof Require NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ValueFlowCertificates.
Module DUTMemoryReportDataZeroOpaqueBindings.
Definition positions := [::56528;21630;21948;17879;18033;18104;17538;17539;17540;17541;17542;17543;17544;17545;17546;17547;17548;17549;17550;17551;17552;17553;17554;17555;17556;17557;17558;17758;17768;18082;21827;56324;17537].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_56528;lo_module_0_stmt_21630;lo_module_0_stmt_21948;lo_module_0_stmt_17879;lo_module_0_stmt_18033;lo_module_0_stmt_18104;lo_module_0_stmt_17538;lo_module_0_stmt_17539;lo_module_0_stmt_17540;lo_module_0_stmt_17541;lo_module_0_stmt_17542;lo_module_0_stmt_17543;lo_module_0_stmt_17544;lo_module_0_stmt_17545;lo_module_0_stmt_17546;lo_module_0_stmt_17547;lo_module_0_stmt_17548;lo_module_0_stmt_17549;lo_module_0_stmt_17550;lo_module_0_stmt_17551;lo_module_0_stmt_17552;lo_module_0_stmt_17553;lo_module_0_stmt_17554;lo_module_0_stmt_17555;lo_module_0_stmt_17556;lo_module_0_stmt_17557;lo_module_0_stmt_17558;lo_module_0_stmt_17758;lo_module_0_stmt_17768;lo_module_0_stmt_18082;lo_module_0_stmt_21827;lo_module_0_stmt_56324;lo_module_0_stmt_17537].
Definition source_at position := nth (@Sskip VarOrder.T)(segment_source_table(Nat.div position 128))(Nat.modulo position 128).
Lemma rows:statements=map source_at positions.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid:all(fun position=>(Nat.modulo position 128<size(segment_source_table(Nat.div position 128))) && type_source_has_leaf(Nat.div position 128)segment_source_tree)positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_filters:all OriginalX0Assertion.x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma member st:List.In st statements ->List.In st lo_module_0_stmts.
Proof.
 rewrite rows. move=> Member. apply List.in_map_iff in Member as[position[Same Member]]. subst st.
 have /andP[Bound Has]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
 rewrite <-segment_source_denote. apply(type_source_leaf_inclusion segment_source_table segment_source_tree(Nat.div position 128)Has).
 exact(type_source_nth_member(@Sskip VarOrder.T)_ _ Bound).
Qed.
Lemma statement_pending st:List.In st statements ->List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split;first exact(member st Member).
 exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ pending_filters Member).
Qed.
Definition declared_fields : seq(VarOrder.T*fgtyp) := [::(45049%num,Fuint 64);(7572%num,Fuint 64);(7955%num,Fuint 64);(41567%num,Fuint 64);(44950%num,Fuint 64);(44976%num,Fuint 64);(41686%num,Fuint 64);(8169%num,Fuint 64);(95%num,Fuint 64);(44938%num,Fuint 3)].
Definition checked_fields := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all(fun field=>TE.find field.1 table==Some field.2)declared_fields|None=>false end.
Lemma canonical_fields:checked_fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque TE.vtyp LoCircuit.LoCircuit.type_env NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma declared_field_type {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)declared_fields ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=canonical_fields. unfold checked_fields in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.

Local Transparent TE.vtyp NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Definition fields : seq(VarOrder.T*fgtyp) := [::(7572%num,Fuint 64);(7955%num,Fuint 64);(41413%num,Fuint 64);(41567%num,Fuint 64);(45023%num,Fuint 64);(44949%num,Fuint 64);(44950%num,Fuint 64);(45250%num,Fuint 64);(44976%num,Fuint 64);(41686%num,Fuint 64);(8169%num,Fuint 64);(95%num,Fuint 64);(44938%num,Fuint 3);(45253%num,Fuint 2)].
Definition node_fields:seq(VarOrder.T*fgtyp):=[::(41413%num,Fuint 64);(45023%num,Fuint 64);(44949%num,Fuint 64);(45250%num,Fuint 64);(45253%num,Fuint 2)].
Definition type_positions:seq nat := [::21630;18013;18023;18033;17539;17540;17541;17542;17552;17543;17544;17545;17553;17556;17546;17547;17554;17557;17555;17558;17758;17537].
Definition type_nodes:seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_21630;lo_module_0_stmt_18013;lo_module_0_stmt_18023;lo_module_0_stmt_18033;lo_module_0_stmt_17539;lo_module_0_stmt_17540;lo_module_0_stmt_17541;lo_module_0_stmt_17542;lo_module_0_stmt_17552;lo_module_0_stmt_17543;lo_module_0_stmt_17544;lo_module_0_stmt_17545;lo_module_0_stmt_17553;lo_module_0_stmt_17556;lo_module_0_stmt_17546;lo_module_0_stmt_17547;lo_module_0_stmt_17554;lo_module_0_stmt_17557;lo_module_0_stmt_17555;lo_module_0_stmt_17558;lo_module_0_stmt_17758;lo_module_0_stmt_17537].
Lemma type_rows:type_nodes=map source_at type_positions.
Proof. vm_compute;reflexivity. Qed.
Lemma type_positions_valid:all(fun position=>(Nat.modulo position 128<size(segment_source_table(Nat.div position 128))) && type_source_has_leaf(Nat.div position 128)segment_source_tree)type_positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma type_pending_filters:all OriginalX0Assertion.x0_pending_filter type_nodes=true.
Proof. vm_compute;reflexivity. Qed.
Lemma type_tags:all(fun st=>match st with Snode _ _=>true|_=>false end)type_nodes=true.
Proof. vm_compute;reflexivity. Qed.
Lemma type_member st:List.In st type_nodes ->List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite type_rows in Member. apply List.in_map_iff in Member as[position[Same Member]]. subst st.
   have /andP[Bound Has]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_positions_valid Member.
   rewrite <-segment_source_denote. apply(type_source_leaf_inclusion segment_source_table segment_source_tree(Nat.div position 128)Has).
   exact(type_source_nth_member(@Sskip VarOrder.T)_ _ Bound).
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_pending_filters Member).
Qed.
Definition type_frontier:seq(VarOrder.T*fgtyp):=[::(45049%num,Fuint 64);(41567%num,Fuint 64);(44950%num,Fuint 64)].
Definition inferred_types:=propagate_node_types type_nodes(frontier_type_table type_frontier).
Lemma node_certificate:all(fun field=>check_type_targets[::field.1]field.2 inferred_types)node_fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma field_partition id typ:List.In(id,typ)fields ->List.In(id,typ)declared_fields \/List.In(id,typ)node_fields.
Proof. cbn[fields declared_fields node_fields List.In];tauto. Qed.
Local Opaque TE.vtyp LoCircuit.LoCircuit.type_env NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Local Opaque propagate_node_types frontier_type_table type_nodes.
Lemma field_type {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)fields ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member. have Parts:=field_partition id typ Member. destruct Parts as[Declared|Node];first exact(declared_field_type view id typ Declared).
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_certificate Node.
 apply(checked_type_targets_sound type_frontier type_nodes[::id]typ(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - unfold frontier_type_facts,type_frontier. repeat(apply List.Forall_cons;[apply declared_field_type;cbn[declared_fields List.In];tauto|]);constructor.
 - apply(formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
   apply List.Forall_forall. move=> st SM.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_tags SM.
   have Pending:=type_member st SM. destruct st;try discriminate Tag.
   exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
 - exact Check.
 - left;reflexivity.
Qed.
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::(@Snode VarOrder.T (7955%num) (@Eref VarOrder.T (7572%num)));(@Snode VarOrder.T (41413%num) (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (7955%num))));(@Snode VarOrder.T (41567%num) (@Eref VarOrder.T (41413%num)));(@Snode VarOrder.T (44911%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (44938%num))));(@Snode VarOrder.T (44949%num) (@Emux VarOrder.T (@Eref VarOrder.T (44911%num)) (@Eref VarOrder.T (41567%num)) (@Eref VarOrder.T (45023%num))));(@Snode VarOrder.T (44950%num) (@Eref VarOrder.T (44949%num)));(@Snode VarOrder.T (45254%num) (@Eprim_unop VarOrder.T (Uextr 38 0) (@Eref VarOrder.T (44957%num))));(@Snode VarOrder.T (45463%num) (@Eprim_unop VarOrder.T (Uextr 7 0) (@Eref VarOrder.T (44950%num))));(@Snode VarOrder.T (45462%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (45463%num)) (@Eref VarOrder.T (45463%num))));(@Snode VarOrder.T (45461%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (45462%num)) (@Eref VarOrder.T (45462%num))));(@Snode VarOrder.T (45456%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (45461%num)) (@Eref VarOrder.T (45461%num))));(@Snode VarOrder.T (45460%num) (@Eprim_unop VarOrder.T (Uextr 15 0) (@Eref VarOrder.T (44950%num))));(@Snode VarOrder.T (45459%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (45460%num)) (@Eref VarOrder.T (45460%num))));(@Snode VarOrder.T (45454%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (45459%num)) (@Eref VarOrder.T (45459%num))));(@Snode VarOrder.T (45458%num) (@Eprim_unop VarOrder.T (Uextr 31 0) (@Eref VarOrder.T (44950%num))));(@Snode VarOrder.T (45452%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (45458%num)) (@Eref VarOrder.T (45458%num))));(@Snode VarOrder.T (45457%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (45253%num))));(@Snode VarOrder.T (45455%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (45253%num))));(@Snode VarOrder.T (45453%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (45253%num))));(@Snode VarOrder.T (45451%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (45253%num))));(@Snode VarOrder.T (45450%num) (@Emux VarOrder.T (@Eref VarOrder.T (45457%num)) (@Eref VarOrder.T (45456%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (45449%num) (@Emux VarOrder.T (@Eref VarOrder.T (45455%num)) (@Eref VarOrder.T (45454%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (45447%num) (@Emux VarOrder.T (@Eref VarOrder.T (45453%num)) (@Eref VarOrder.T (45452%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (45445%num) (@Emux VarOrder.T (@Eref VarOrder.T (45451%num)) (@Eref VarOrder.T (44950%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (45448%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45450%num)) (@Eref VarOrder.T (45449%num))));(@Snode VarOrder.T (45446%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45448%num)) (@Eref VarOrder.T (45447%num))));(@Snode VarOrder.T (45262%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45446%num)) (@Eref VarOrder.T (45445%num))));(@Snode VarOrder.T (45250%num) (@Eref VarOrder.T (45262%num)));(@Snode VarOrder.T (44976%num) (@Eref VarOrder.T (45250%num)));(@Snode VarOrder.T (41686%num) (@Eref VarOrder.T (44976%num)));(@Snode VarOrder.T (8169%num) (@Eref VarOrder.T (41686%num)));(@Snode VarOrder.T (95%num) (@Eref VarOrder.T (8169%num)))].
Lemma reference_as_node {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)sink source:
 List.In(@Sfcnct VarOrder.T sink(@Eref VarOrder.T source))statements ->List.In(sink,Fuint 64)fields ->List.In(source,Fuint 64)fields ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)sink(@Eref VarOrder.T source).
Proof.
 move=> Member Sink Source. have ST:=field_type view _ _ Sink. have SR:=field_type view _ _ Source.
 split;first by cbn[LoFirrtl.type_of_fexpr];rewrite ST SR.
 exists(Store.acc source(ActualRegisterLane.ActualRegisterLane.lane_store view)). split.
 - rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(@Eref VarOrder.T source)choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody sink)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true)).
   by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
 - cbn[LoFirrtl.type_of_fexpr]. rewrite SR.
   exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view sink source 64(statement_pending _ Member)ST).
Qed.
Theorem equations {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
Proof.
 unfold nodes.
 constructor.
 - exact(reference_as_node view 7955%num 7572%num ltac:(cbn[statements List.In];tauto)ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41413%num (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (7955%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(reference_as_node view 41567%num 41413%num ltac:(cbn[statements List.In];tauto)ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44911%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (44938%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44949%num (@Emux VarOrder.T (@Eref VarOrder.T (44911%num)) (@Eref VarOrder.T (41567%num)) (@Eref VarOrder.T (45023%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(reference_as_node view 44950%num 44949%num ltac:(cbn[statements List.In];tauto)ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45254%num (@Eprim_unop VarOrder.T (Uextr 38 0) (@Eref VarOrder.T (44957%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45463%num (@Eprim_unop VarOrder.T (Uextr 7 0) (@Eref VarOrder.T (44950%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45462%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (45463%num)) (@Eref VarOrder.T (45463%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45461%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (45462%num)) (@Eref VarOrder.T (45462%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45456%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (45461%num)) (@Eref VarOrder.T (45461%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45460%num (@Eprim_unop VarOrder.T (Uextr 15 0) (@Eref VarOrder.T (44950%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45459%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (45460%num)) (@Eref VarOrder.T (45460%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45454%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (45459%num)) (@Eref VarOrder.T (45459%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45458%num (@Eprim_unop VarOrder.T (Uextr 31 0) (@Eref VarOrder.T (44950%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45452%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (45458%num)) (@Eref VarOrder.T (45458%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45457%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (45253%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45455%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (45253%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45453%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (45253%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45451%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (45253%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45450%num (@Emux VarOrder.T (@Eref VarOrder.T (45457%num)) (@Eref VarOrder.T (45456%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45449%num (@Emux VarOrder.T (@Eref VarOrder.T (45455%num)) (@Eref VarOrder.T (45454%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45447%num (@Emux VarOrder.T (@Eref VarOrder.T (45453%num)) (@Eref VarOrder.T (45452%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45445%num (@Emux VarOrder.T (@Eref VarOrder.T (45451%num)) (@Eref VarOrder.T (44950%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45448%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45450%num)) (@Eref VarOrder.T (45449%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45446%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45448%num)) (@Eref VarOrder.T (45447%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45262%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45446%num)) (@Eref VarOrder.T (45445%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45250%num (@Eref VarOrder.T (45262%num)) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(reference_as_node view 44976%num 45250%num ltac:(cbn[statements List.In];tauto)ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)).
 constructor.
 - exact(reference_as_node view 41686%num 44976%num ltac:(cbn[statements List.In];tauto)ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)).
 constructor.
 - exact(reference_as_node view 8169%num 41686%num ltac:(cbn[statements List.In];tauto)ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)).
 constructor.
 - exact(reference_as_node view 95%num 8169%num ltac:(cbn[statements List.In];tauto)ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)).
 constructor.
Qed.
Print Assumptions equations.
End DUTMemoryReportDataZeroOpaqueBindings.
