From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutUpdated Require Import UpdatedStatic ResetExecution.
From NutUpdated Require Import TLBExecution.
From NutProof Require Import TypeFlowCertificates ValueFlowCertificates ImmediatePayloadNodeSemantics.
(* DUTMemoryReportDataZeroOpaqueBindings, bound to the new AST.
   The local type proof uses the same slice and the current edge view. *)
Module DUTMemoryReportDataZeroOpaqueBindings.
Definition x0_pending_filter (st:LoCircuit.LoCircuit.stmt) := match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~ (v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end.
Definition initial_check (kv:VarOrder.T * fgtyp) :=
 TE.vtyp kv.1 (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == kv.2.
Definition positions := [::94085;22994;23512;18326;18480;18551;17985;17986;17987;17988;17989;17990;17991;17992;17993;17994;17995;17996;17997;17998;17999;18000;18001;18002;18003;18004;18005;18205;18215;18529;23191;93881;17984].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_94085;lo_module_0_stmt_22994;lo_module_0_stmt_23512;lo_module_0_stmt_18326;lo_module_0_stmt_18480;lo_module_0_stmt_18551;lo_module_0_stmt_17985;lo_module_0_stmt_17986;lo_module_0_stmt_17987;lo_module_0_stmt_17988;lo_module_0_stmt_17989;lo_module_0_stmt_17990;lo_module_0_stmt_17991;lo_module_0_stmt_17992;lo_module_0_stmt_17993;lo_module_0_stmt_17994;lo_module_0_stmt_17995;lo_module_0_stmt_17996;lo_module_0_stmt_17997;lo_module_0_stmt_17998;lo_module_0_stmt_17999;lo_module_0_stmt_18000;lo_module_0_stmt_18001;lo_module_0_stmt_18002;lo_module_0_stmt_18003;lo_module_0_stmt_18004;lo_module_0_stmt_18005;lo_module_0_stmt_18205;lo_module_0_stmt_18215;lo_module_0_stmt_18529;lo_module_0_stmt_23191;lo_module_0_stmt_93881;lo_module_0_stmt_17984].
Lemma rows : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n := size lo_module_0_stmts in all (fun i => i < n) positions.
Proof. vm_compute. reflexivity. Qed.
Definition declared_fields : seq(VarOrder.T*fgtyp) := [::(80133%num,Fuint 64);(7572%num,Fuint 64);(8355%num,Fuint 64);(76053%num,Fuint 64);(80153%num,Fuint 64);(80179%num,Fuint 64);(76372%num,Fuint 64);(8569%num,Fuint 64);(95%num,Fuint 64);(80141%num,Fuint 3)].
Lemma pending_filters : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_types : all initial_check declared_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) declared_fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma declared_field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) declared_fields ->
 TE.vtyp identifier (ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
 have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member.
 cbn [initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
Qed.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -rows. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds H).
Qed.
Lemma statement_pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. have Full:=member st Member.
 have Kept:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ pending_filters Member.
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; [exact Full|exact Kept].
Qed.
Print Assumptions statement_pending.





Definition fields : seq(VarOrder.T*fgtyp) := [::(7572%num,Fuint 64);(8355%num,Fuint 64);(75899%num,Fuint 64);(76053%num,Fuint 64);(80226%num,Fuint 64);(80152%num,Fuint 64);(80153%num,Fuint 64);(80453%num,Fuint 64);(80179%num,Fuint 64);(76372%num,Fuint 64);(8569%num,Fuint 64);(95%num,Fuint 64);(80141%num,Fuint 3);(80456%num,Fuint 2)].
Definition node_fields:seq(VarOrder.T*fgtyp):=[::(75899%num,Fuint 64);(80226%num,Fuint 64);(80152%num,Fuint 64);(80453%num,Fuint 64);(80456%num,Fuint 2)].
Definition type_positions:seq nat := [::18427;18435;18443;18451;22994;18460;18470;18480;17986;17987;17988;17989;17999;17990;17991;17992;18000;18003;17993;17994;18001;18004;18002;18005;18205;17984].
Definition type_nodes:seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_18427;lo_module_0_stmt_18435;lo_module_0_stmt_18443;lo_module_0_stmt_18451;lo_module_0_stmt_22994;lo_module_0_stmt_18460;lo_module_0_stmt_18470;lo_module_0_stmt_18480;lo_module_0_stmt_17986;lo_module_0_stmt_17987;lo_module_0_stmt_17988;lo_module_0_stmt_17989;lo_module_0_stmt_17999;lo_module_0_stmt_17990;lo_module_0_stmt_17991;lo_module_0_stmt_17992;lo_module_0_stmt_18000;lo_module_0_stmt_18003;lo_module_0_stmt_17993;lo_module_0_stmt_17994;lo_module_0_stmt_18001;lo_module_0_stmt_18004;lo_module_0_stmt_18002;lo_module_0_stmt_18005;lo_module_0_stmt_18205;lo_module_0_stmt_17984].
Lemma type_rows : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) type_positions = type_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma type_bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) type_positions.
Proof. vm_compute. reflexivity. Qed.
Lemma type_tags:all(fun st=>match st with Snode _ _=>true|_=>false end)type_nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_member st:List.In st type_nodes ->List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> H. have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_tags H.
 have M : List.In st lo_module_0_stmts.
 { rewrite -type_rows in H. apply (selected_nth_member (@Sskip VarOrder.T) _ type_positions); last exact H.
   move=> i K. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_bounds K). }
 destruct st;try discriminate Tag. exact (snode_is_pending _ _ _ M).
Qed.
Definition type_frontier:seq(VarOrder.T*fgtyp):=[::(80133%num,Fuint 64);(76053%num,Fuint 64);(80153%num,Fuint 64)].
Definition inferred_types:=propagate_node_types type_nodes(frontier_type_table type_frontier).
Lemma node_certificate:all(fun field=>check_type_targets[::field.1]field.2 inferred_types)node_fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma field_partition id typ:List.In(id,typ)fields ->List.In(id,typ)declared_fields \/List.In(id,typ)node_fields.
Proof. cbn[fields declared_fields node_fields List.In];tauto. Qed.
Local Opaque TE.vtyp LoCircuit.LoCircuit.type_env.
Local Opaque propagate_node_types frontier_type_table type_nodes.
Lemma field_type {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)fields ->TE.vtyp id(ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member. have Parts:=field_partition id typ Member. destruct Parts as[Declared|Node];first exact(declared_field_type view id typ Declared).
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_certificate Node.
 apply(checked_type_targets_sound type_frontier type_nodes[::id]typ(ActualFlatEdgeView.view_types view)).
 - unfold frontier_type_facts,type_frontier. repeat(apply List.Forall_cons;[apply declared_field_type;cbn[declared_fields List.In];tauto|]);constructor.
 - apply(formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)).
   apply List.Forall_forall. move=> st SM.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_tags SM.
   have Pending:=type_member st SM. destruct st;try discriminate Tag.
   exact(ActualFlatEdgeView.view_nodes view _ _ Pending).
 - exact Check.
 - left;reflexivity.
Qed.
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::(@Snode VarOrder.T (8355%num) (@Eref VarOrder.T (7572%num)));(@Snode VarOrder.T (75899%num) (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (8355%num))));(@Snode VarOrder.T (76053%num) (@Eref VarOrder.T (75899%num)));(@Snode VarOrder.T (80114%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (80141%num))));(@Snode VarOrder.T (80152%num) (@Emux VarOrder.T (@Eref VarOrder.T (80114%num)) (@Eref VarOrder.T (76053%num)) (@Eref VarOrder.T (80226%num))));(@Snode VarOrder.T (80153%num) (@Eref VarOrder.T (80152%num)));(@Snode VarOrder.T (80457%num) (@Eprim_unop VarOrder.T (Uextr 38 0) (@Eref VarOrder.T (80160%num))));(@Snode VarOrder.T (80666%num) (@Eprim_unop VarOrder.T (Uextr 7 0) (@Eref VarOrder.T (80153%num))));(@Snode VarOrder.T (80665%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (80666%num)) (@Eref VarOrder.T (80666%num))));(@Snode VarOrder.T (80664%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (80665%num)) (@Eref VarOrder.T (80665%num))));(@Snode VarOrder.T (80659%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (80664%num)) (@Eref VarOrder.T (80664%num))));(@Snode VarOrder.T (80663%num) (@Eprim_unop VarOrder.T (Uextr 15 0) (@Eref VarOrder.T (80153%num))));(@Snode VarOrder.T (80662%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (80663%num)) (@Eref VarOrder.T (80663%num))));(@Snode VarOrder.T (80657%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (80662%num)) (@Eref VarOrder.T (80662%num))));(@Snode VarOrder.T (80661%num) (@Eprim_unop VarOrder.T (Uextr 31 0) (@Eref VarOrder.T (80153%num))));(@Snode VarOrder.T (80655%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (80661%num)) (@Eref VarOrder.T (80661%num))));(@Snode VarOrder.T (80660%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (80456%num))));(@Snode VarOrder.T (80658%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (80456%num))));(@Snode VarOrder.T (80656%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (80456%num))));(@Snode VarOrder.T (80654%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (80456%num))));(@Snode VarOrder.T (80653%num) (@Emux VarOrder.T (@Eref VarOrder.T (80660%num)) (@Eref VarOrder.T (80659%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (80652%num) (@Emux VarOrder.T (@Eref VarOrder.T (80658%num)) (@Eref VarOrder.T (80657%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (80650%num) (@Emux VarOrder.T (@Eref VarOrder.T (80656%num)) (@Eref VarOrder.T (80655%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (80648%num) (@Emux VarOrder.T (@Eref VarOrder.T (80654%num)) (@Eref VarOrder.T (80153%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (80651%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (80653%num)) (@Eref VarOrder.T (80652%num))));(@Snode VarOrder.T (80649%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (80651%num)) (@Eref VarOrder.T (80650%num))));(@Snode VarOrder.T (80465%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (80649%num)) (@Eref VarOrder.T (80648%num))));(@Snode VarOrder.T (80453%num) (@Eref VarOrder.T (80465%num)));(@Snode VarOrder.T (80179%num) (@Eref VarOrder.T (80453%num)));(@Snode VarOrder.T (76372%num) (@Eref VarOrder.T (80179%num)));(@Snode VarOrder.T (8569%num) (@Eref VarOrder.T (76372%num)));(@Snode VarOrder.T (95%num) (@Eref VarOrder.T (8569%num)))].
Lemma reference_as_node {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states)sink source:
 List.In(@Sfcnct VarOrder.T sink(@Eref VarOrder.T source))statements ->List.In(sink,Fuint 64)fields ->List.In(source,Fuint 64)fields ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)sink(@Eref VarOrder.T source).
Proof.
 move=> Member Sink Source. have ST:=field_type view _ _ Sink. have SR:=field_type view _ _ Source.
 split;first by cbn[LoFirrtl.type_of_fexpr];rewrite ST SR.
 exists(Store.acc source(ActualRegisterLane.lane_store view)). split.
 - rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(@Eref VarOrder.T source)choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody sink)(ActualRegisterLane.lane_store view)(ActualFlatEdgeView.view_types view)(erefl true)).
   by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
 - cbn[LoFirrtl.type_of_fexpr]. rewrite SR.
   exact(ActualRegisterLane.lane_reference_connection view sink source 64(statement_pending _ Member)ST).
Qed.
Theorem equations {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view))nodes.
Proof.
 unfold nodes.
 constructor.
 - exact(reference_as_node view 8355%num 7572%num ltac:(cbn[statements List.In];tauto)ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 75899%num (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (8355%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(reference_as_node view 76053%num 75899%num ltac:(cbn[statements List.In];tauto)ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80114%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (80141%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80152%num (@Emux VarOrder.T (@Eref VarOrder.T (80114%num)) (@Eref VarOrder.T (76053%num)) (@Eref VarOrder.T (80226%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(reference_as_node view 80153%num 80152%num ltac:(cbn[statements List.In];tauto)ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80457%num (@Eprim_unop VarOrder.T (Uextr 38 0) (@Eref VarOrder.T (80160%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80666%num (@Eprim_unop VarOrder.T (Uextr 7 0) (@Eref VarOrder.T (80153%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80665%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (80666%num)) (@Eref VarOrder.T (80666%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80664%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (80665%num)) (@Eref VarOrder.T (80665%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80659%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (80664%num)) (@Eref VarOrder.T (80664%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80663%num (@Eprim_unop VarOrder.T (Uextr 15 0) (@Eref VarOrder.T (80153%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80662%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (80663%num)) (@Eref VarOrder.T (80663%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80657%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (80662%num)) (@Eref VarOrder.T (80662%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80661%num (@Eprim_unop VarOrder.T (Uextr 31 0) (@Eref VarOrder.T (80153%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80655%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (80661%num)) (@Eref VarOrder.T (80661%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80660%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (80456%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80658%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (80456%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80656%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (80456%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80654%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (80456%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80653%num (@Emux VarOrder.T (@Eref VarOrder.T (80660%num)) (@Eref VarOrder.T (80659%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80652%num (@Emux VarOrder.T (@Eref VarOrder.T (80658%num)) (@Eref VarOrder.T (80657%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80650%num (@Emux VarOrder.T (@Eref VarOrder.T (80656%num)) (@Eref VarOrder.T (80655%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80648%num (@Emux VarOrder.T (@Eref VarOrder.T (80654%num)) (@Eref VarOrder.T (80153%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80651%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (80653%num)) (@Eref VarOrder.T (80652%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80649%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (80651%num)) (@Eref VarOrder.T (80650%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80465%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (80649%num)) (@Eref VarOrder.T (80648%num))) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(ActualFlatEdgeView.view_nodes view 80453%num (@Eref VarOrder.T (80465%num)) ltac:(apply statement_pending;cbn[statements List.In];tauto)).
 constructor.
 - exact(reference_as_node view 80179%num 80453%num ltac:(cbn[statements List.In];tauto)ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)).
 constructor.
 - exact(reference_as_node view 76372%num 80179%num ltac:(cbn[statements List.In];tauto)ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)).
 constructor.
 - exact(reference_as_node view 8569%num 76372%num ltac:(cbn[statements List.In];tauto)ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)).
 constructor.
 - exact(reference_as_node view 95%num 8569%num ltac:(cbn[statements List.In];tauto)ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)).
 constructor.
Qed.
Print Assumptions equations.
End DUTMemoryReportDataZeroOpaqueBindings.
