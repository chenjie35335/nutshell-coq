From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets TypeFlowCertificates LoExpressionFacts.
Module DUTALUBitwise64Bindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_17454;lo_module_0_stmt_17475;lo_module_0_stmt_17481;lo_module_0_stmt_17482;lo_module_0_stmt_17492;lo_module_0_stmt_17493;lo_module_0_stmt_17494;lo_module_0_stmt_17495;lo_module_0_stmt_17496;lo_module_0_stmt_17497;lo_module_0_stmt_17498;lo_module_0_stmt_17499;lo_module_0_stmt_17500;lo_module_0_stmt_17501;lo_module_0_stmt_17502;lo_module_0_stmt_17508;lo_module_0_stmt_17513;lo_module_0_stmt_17586;lo_module_0_stmt_17796;lo_module_0_stmt_17477;lo_module_0_stmt_17457;lo_module_0_stmt_17456;lo_module_0_stmt_17458;lo_module_0_stmt_17478;lo_module_0_stmt_17479;lo_module_0_stmt_17465;lo_module_0_stmt_17462;lo_module_0_stmt_17466;lo_module_0_stmt_17460;lo_module_0_stmt_17461;lo_module_0_stmt_17459;lo_module_0_stmt_17468;lo_module_0_stmt_17470;lo_module_0_stmt_17480;lo_module_0_stmt_17483;lo_module_0_stmt_17484;lo_module_0_stmt_17485;lo_module_0_stmt_17506;lo_module_0_stmt_17503;lo_module_0_stmt_17507;lo_module_0_stmt_17575;lo_module_0_stmt_17576;lo_module_0_stmt_17577;lo_module_0_stmt_17578;lo_module_0_stmt_17581;lo_module_0_stmt_17582;lo_module_0_stmt_17583;lo_module_0_stmt_17584;lo_module_0_stmt_17585;lo_module_0_stmt_17449;lo_module_0_stmt_17450;lo_module_0_stmt_17451;lo_module_0_stmt_17447;lo_module_0_stmt_17452;lo_module_0_stmt_17453;lo_module_0_stmt_17487;lo_module_0_stmt_17489;lo_module_0_stmt_17491].
Definition positions : seq nat := [::17454;17475;17481;17482;17492;17493;17494;17495;17496;17497;17498;17499;17500;17501;17502;17508;17513;17586;17796;17477;17457;17456;17458;17478;17479;17465;17462;17466;17460;17461;17459;17468;17470;17480;17483;17484;17485;17506;17503;17507;17575;17576;17577;17578;17581;17582;17583;17584;17585;17449;17450;17451;17447;17452;17453;17487;17489;17491].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Definition x0_pending_filter st := match st with
 | Sskip | Swire _ _ | Sreg _ => false
 | Sfcnct v _ | Sinvalid v => ~~ (v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end.
Lemma filter_certificate : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter_certificate Member).
Qed.
Definition wires : seq (VarOrder.T*fgtyp) := [::(76105%num,Fuint 64);(76104%num,Fuint 64);(76381%num,Fuint 64);(76103%num,Fuint 7);(76100%num,Fuint 39)].

Definition type_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_17477;lo_module_0_stmt_17457;lo_module_0_stmt_17456;lo_module_0_stmt_17458;lo_module_0_stmt_17478;lo_module_0_stmt_17479;lo_module_0_stmt_17454;lo_module_0_stmt_17465;lo_module_0_stmt_17462;lo_module_0_stmt_17466;lo_module_0_stmt_17460;lo_module_0_stmt_17461;lo_module_0_stmt_17459;lo_module_0_stmt_17468;lo_module_0_stmt_17470;lo_module_0_stmt_17480;lo_module_0_stmt_17481;lo_module_0_stmt_17482;lo_module_0_stmt_17483;lo_module_0_stmt_17484;lo_module_0_stmt_17485;lo_module_0_stmt_17506;lo_module_0_stmt_17503;lo_module_0_stmt_17507;lo_module_0_stmt_17575;lo_module_0_stmt_17576;lo_module_0_stmt_17577;lo_module_0_stmt_17578;lo_module_0_stmt_17581;lo_module_0_stmt_17582;lo_module_0_stmt_17583;lo_module_0_stmt_17584;lo_module_0_stmt_17585;lo_module_0_stmt_17449;lo_module_0_stmt_17450;lo_module_0_stmt_17451;lo_module_0_stmt_17447;lo_module_0_stmt_17452;lo_module_0_stmt_17453;lo_module_0_stmt_17487;lo_module_0_stmt_17489;lo_module_0_stmt_17491;lo_module_0_stmt_17493;lo_module_0_stmt_17495;lo_module_0_stmt_17497;lo_module_0_stmt_17499;lo_module_0_stmt_17501;lo_module_0_stmt_17508;lo_module_0_stmt_17475;lo_module_0_stmt_17586;lo_module_0_stmt_17492;lo_module_0_stmt_17494;lo_module_0_stmt_17496;lo_module_0_stmt_17498;lo_module_0_stmt_17500;lo_module_0_stmt_17502;lo_module_0_stmt_17513].
Definition type_frontier := wires.
Definition targets64 : seq VarOrder.T := [::76105%num;76104%num;76381%num;81013%num;81029%num;81026%num;81032%num;81022%num;81015%num;80945%num].
Lemma certificate64 : check_type_targets targets64 (Fuint 64) (propagate_node_types type_nodes (frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets65 : seq VarOrder.T := [::81034%num;81031%num;81028%num;81025%num;81021%num;81014%num;80944%num;80771%num].
Lemma certificate65 : check_type_targets targets65 (Fuint 65) (propagate_node_types type_nodes (frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets4 : seq VarOrder.T := [::81024%num].
Lemma certificate4 : check_type_targets targets4 (Fuint 4) (propagate_node_types type_nodes (frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets1 : seq VarOrder.T := [::81035%num;81033%num;81030%num;81027%num;81023%num;81016%num;80840%num].
Lemma certificate1 : check_type_targets targets1 (Fuint 1) (propagate_node_types type_nodes (frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets7 : seq VarOrder.T := [::76103%num].
Lemma certificate7 : check_type_targets targets7 (Fuint 7) (propagate_node_types type_nodes (frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
End DUTALUBitwise64Bindings.
Module DUTALUBitwise64WireTypes.
Definition typed_fields : seq (VarOrder.T * fgtyp) := [::(76105%num,Fuint 64);(76104%num,Fuint 64);(76381%num,Fuint 64);(76103%num,Fuint 7);(76100%num,Fuint 39)].
Definition wire_initial_check (kv:VarOrder.T*fgtyp) := TE.vtyp kv.1 (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == kv.2.
Lemma initial_types : all wire_initial_check typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) typed_fields ->
 TE.vtyp identifier (ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
 have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member.
 cbn [wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
Qed.
End DUTALUBitwise64WireTypes.
Module DUTALUBitwise64LocalFacts.







Inductive operation := XorOp | OrOp | AndOp.
Definition tag op : nat := match op with XorOp=>4|OrOp=>6|AndOp=>7 end.
Definition calculate op := match op with XorOp=>xorB|OrOp=>orB|AndOp=>andB end.
Definition leaf op : VarOrder.T := match op with XorOp=>81013%num|OrOp=>81029%num|AndOp=>81026%num end.
Definition control_nodes : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_17475;lo_module_0_stmt_17492;lo_module_0_stmt_17494;lo_module_0_stmt_17496;lo_module_0_stmt_17498;lo_module_0_stmt_17500;lo_module_0_stmt_17502;lo_module_0_stmt_17513].
Definition frontier op := [::(76103%num,(Fuint 7,from_nat 7 (tag op)))].
Definition control_fields op : seq (VarOrder.T*bool) := [::
 (81035%num,match op with XorOp=>true|_=>false end);(81033%num,false);
 (81030%num,match op with OrOp=>true|_=>false end);
 (81027%num,match op with AndOp=>true|_=>false end);
 (81023%num,false);(81016%num,false);(80840%num,false)].
Lemma type_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) DUTALUBitwise64Bindings.type_nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_included : List.Forall (fun st=>List.In st DUTALUBitwise64Bindings.statements) DUTALUBitwise64Bindings.type_nodes.
Proof. unfold DUTALUBitwise64Bindings.type_nodes. repeat (apply List.Forall_cons;[cbn [DUTALUBitwise64Bindings.statements List.In];tauto|]). constructor. Qed.
Lemma control_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) control_nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_included : List.Forall (fun st=>List.In st DUTALUBitwise64Bindings.statements) control_nodes.
Proof. unfold control_nodes. repeat (apply List.Forall_cons;[cbn [DUTALUBitwise64Bindings.statements List.In];tauto|]). constructor. Qed.
Lemma control_certificate op : all (fun field=>NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target field.1 (Fuint 1) [::field.2]
 (NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier op) control_nodes)) (control_fields op)=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Local Opaque UpdatedNutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp firrtl.LoCircuit.LoCircuit.fit.
Lemma wire_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) DUTALUBitwise64Bindings.wires ->
 TE.vtyp identifier (ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 exact (DUTALUBitwise64WireTypes.field_type view identifier typ Member).
Qed.
Lemma actual_nodes {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) nodes :
 all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true ->
 List.Forall (fun st=>List.In st DUTALUBitwise64Bindings.statements) nodes ->
 List.Forall (NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::] (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)) nodes.
Proof.
 move=> Tags Included. apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Tags Member.
 have InB:=(proj1 (List.Forall_forall _ _) Included) st Member.
 have Pending:=DUTALUBitwise64Bindings.pending st InB. destruct st; try discriminate Tag.
 exact (ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Lemma type_facts {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (ActualFlatEdgeView.view_types view) DUTALUBitwise64Bindings.type_frontier /\
 List.Forall (type_node_equation (ActualFlatEdgeView.view_types view)) DUTALUBitwise64Bindings.type_nodes.
Proof.
 split.
 - apply List.Forall_forall. move=> [id typ] Member. exact (wire_type view id typ Member).
 - apply (formal_node_equations_give_type_equations choices phase [::] (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)).
   exact (actual_nodes view DUTALUBitwise64Bindings.type_nodes type_tags type_included).
Qed.
Lemma type64 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTALUBitwise64Bindings.targets64 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTALUBitwise64Bindings.type_frontier DUTALUBitwise64Bindings.type_nodes DUTALUBitwise64Bindings.targets64 (Fuint 64) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTALUBitwise64Bindings.certificate64 identifier Member).
Qed.
Lemma type65 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTALUBitwise64Bindings.targets65 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 65.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTALUBitwise64Bindings.type_frontier DUTALUBitwise64Bindings.type_nodes DUTALUBitwise64Bindings.targets65 (Fuint 65) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTALUBitwise64Bindings.certificate65 identifier Member).
Qed.
Lemma type4 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTALUBitwise64Bindings.targets4 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 4.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTALUBitwise64Bindings.type_frontier DUTALUBitwise64Bindings.type_nodes DUTALUBitwise64Bindings.targets4 (Fuint 4) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTALUBitwise64Bindings.certificate4 identifier Member).
Qed.
Lemma type1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTALUBitwise64Bindings.targets1 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTALUBitwise64Bindings.type_frontier DUTALUBitwise64Bindings.type_nodes DUTALUBitwise64Bindings.targets1 (Fuint 1) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTALUBitwise64Bindings.certificate1 identifier Member).
Qed.
Lemma type7 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTALUBitwise64Bindings.targets7 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 7.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTALUBitwise64Bindings.type_frontier DUTALUBitwise64Bindings.type_nodes DUTALUBitwise64Bindings.targets7 (Fuint 7) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTALUBitwise64Bindings.certificate7 identifier Member).
Qed.
Theorem control_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) op identifier bit :
 Store.acc (76103%num)(ActualRegisterLane.lane_store view)=from_nat 7 (tag op) ->
 List.In (identifier,bit) (control_fields op) -> Store.acc identifier (ActualRegisterLane.lane_store view)=[::bit].
Proof.
 move=> Selected Member.
 have Frontiers:NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)(frontier op).
 { constructor; last constructor. split; last exact Selected.
   apply (type7 view). cbn [DUTALUBitwise64Bindings.targets7 List.In];tauto. }
 have Equations:=actual_nodes view control_nodes control_tags control_included.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (control_certificate op) Member.
 exact (proj2 (NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) Frontiers Equations Check)).
Qed.
End DUTALUBitwise64LocalFacts.
Module DUTALUBitwise64LocalOutput.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp LoCircuit.LoCircuit.fit.
Ltac member := apply DUTALUBitwise64Bindings.pending;cbn [DUTALUBitwise64Bindings.statements List.In];tauto.
Ltac type64 := apply DUTALUBitwise64LocalFacts.type64;cbn [DUTALUBitwise64Bindings.targets64 List.In];tauto.
Ltac type65 := apply DUTALUBitwise64LocalFacts.type65;cbn [DUTALUBitwise64Bindings.targets65 List.In];tauto.
Lemma leaf_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) op :
 Store.acc (DUTALUBitwise64LocalFacts.leaf op)(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(DUTALUBitwise64LocalFacts.calculate op
 (Store.acc (76105%num)(ActualRegisterLane.lane_store view))(Store.acc (76104%num)(ActualRegisterLane.lane_store view))).
Proof.
 have Left:TE.vtyp (76105%num)(ActualFlatEdgeView.view_types view)=Fuint 64 by type64.
 have Right:TE.vtyp (76104%num)(ActualFlatEdgeView.view_types view)=Fuint 64 by type64.
 destruct op.
 - have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (81013%num) _
   (ActualFlatEdgeView.view_nodes view (81013%num) (@Eprim_binop VarOrder.T Bxor (@Eref VarOrder.T (76105%num)) (@Eref VarOrder.T (76104%num))) ltac:(member)) erefl.
   rewrite value_binary in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
   rewrite Left Right !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn [LoFirrtl.ebinop_op] in Value.
   rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value. exact Value.
 - have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (81029%num) _
   (ActualFlatEdgeView.view_nodes view (81029%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (76105%num)) (@Eref VarOrder.T (76104%num))) ltac:(member)) erefl.
   rewrite value_binary in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
   rewrite Left Right !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn [LoFirrtl.ebinop_op] in Value.
   rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value. exact Value.
 - have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (81026%num) _
   (ActualFlatEdgeView.view_nodes view (81026%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (76105%num)) (@Eref VarOrder.T (76104%num))) ltac:(member)) erefl.
   rewrite value_binary in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
   rewrite Left Right !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn [LoFirrtl.ebinop_op] in Value.
   rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value. exact Value.
Qed.
Lemma mux_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) sink control left right bit :
 List.In (@Snode VarOrder.T sink (@Emux VarOrder.T (@Eref VarOrder.T control) (@Eref VarOrder.T left) (@Eref VarOrder.T right))) DUTALUBitwise64Bindings.statements ->
 TE.vtyp left (ActualFlatEdgeView.view_types view)=Fuint 64 -> TE.vtyp right (ActualFlatEdgeView.view_types view)=Fuint 65 ->
 Store.acc control (ActualRegisterLane.lane_store view)=[::bit] ->
 Store.acc sink (ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)
 (if bit then zext 1 (Store.acc left (ActualRegisterLane.lane_store view)) else Store.acc right (ActualRegisterLane.lane_store view)).
Proof.
 move=> Member Left Right Control.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ sink _ (ActualFlatEdgeView.view_nodes view sink _ (DUTALUBitwise64Bindings.pending _ Member)) erefl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite Left Right Control in Value.
 destruct bit;cbn -[LoCircuit.LoCircuit.fit zext] in Value;rewrite ?zext0 in Value;exact Value.
Qed.
Lemma output_low {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (76381%num)(ActualRegisterLane.lane_store view)=low 64 (Store.acc (80771%num)(ActualRegisterLane.lane_store view)).
Proof.
 have [word [Value Sink]]:=ActualFlatEdgeView.view_connections view (76381%num)
 (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (80771%num))) ltac:(member).
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (80771%num))) choices phase [::]
 (LoFormalExpr.LoFormalExpr.ConnectionBody (76381%num))(ActualRegisterLane.lane_store view)(ActualFlatEdgeView.view_types view) erefl) in Value.
 have Equal:=Some_inj Value. subst word.
 change (Store.acc (76381%num)(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(TE.vtyp (76381%num)(ActualFlatEdgeView.view_types view))
 (extract 63 0(Store.acc (80771%num)(ActualRegisterLane.lane_store view)))) in Sink.
 have Typ:TE.vtyp (76381%num)(ActualFlatEdgeView.view_types view)=Fuint 64 by type64.
 rewrite Typ ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in Sink.
 have Extract:extract 63 0(Store.acc (80771%num)(ActualRegisterLane.lane_store view))=low 64(Store.acc (80771%num)(ActualRegisterLane.lane_store view)).
 { symmetry. exact (@low_as_extract 64 _ erefl). }
 rewrite Extract low_low in Sink;[exact Sink|reflexivity].
Qed.
Lemma low_padded word : low 64(LoCircuit.LoCircuit.fit(Fuint 65)(zext 1(LoCircuit.LoCircuit.fit(Fuint 64) word)))=LoCircuit.LoCircuit.fit(Fuint 64) word.
Proof.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low; last reflexivity.
 have Size:size(low 64 word) = 64 by rewrite size_low.
 have Padding:=@low_zext 1 (low 64 word). rewrite Size in Padding. exact Padding.
Qed.
Theorem selected_output {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) op :
 Store.acc (76103%num)(ActualRegisterLane.lane_store view)=from_nat 7(DUTALUBitwise64LocalFacts.tag op) ->
 Store.acc (76381%num)(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(DUTALUBitwise64LocalFacts.calculate op
 (Store.acc (76105%num)(ActualRegisterLane.lane_store view))(Store.acc (76104%num)(ActualRegisterLane.lane_store view))).
Proof.
 move=> Selected.
 have Leaf:=leaf_value view op.
 have Control45832:=DUTALUBitwise64LocalFacts.control_value view op (81035%num) (match op with DUTALUBitwise64LocalFacts.XorOp=>true|_=>false end) Selected ltac:(cbn [DUTALUBitwise64LocalFacts.control_fields List.In];tauto).
 have E45828:=mux_value view (81031%num) (81035%num) (81013%num) (81034%num) (match op with DUTALUBitwise64LocalFacts.XorOp=>true|_=>false end)
 ltac:(cbn [DUTALUBitwise64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45832.
 have Control45830:=DUTALUBitwise64LocalFacts.control_value view op (81033%num) (false) Selected ltac:(cbn [DUTALUBitwise64LocalFacts.control_fields List.In];tauto).
 have E45825:=mux_value view (81028%num) (81033%num) (81032%num) (81031%num) (false)
 ltac:(cbn [DUTALUBitwise64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45830.
 have Control45827:=DUTALUBitwise64LocalFacts.control_value view op (81030%num) (match op with DUTALUBitwise64LocalFacts.OrOp=>true|_=>false end) Selected ltac:(cbn [DUTALUBitwise64LocalFacts.control_fields List.In];tauto).
 have E45822:=mux_value view (81025%num) (81030%num) (81029%num) (81028%num) (match op with DUTALUBitwise64LocalFacts.OrOp=>true|_=>false end)
 ltac:(cbn [DUTALUBitwise64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45827.
 have Control45824:=DUTALUBitwise64LocalFacts.control_value view op (81027%num) (match op with DUTALUBitwise64LocalFacts.AndOp=>true|_=>false end) Selected ltac:(cbn [DUTALUBitwise64LocalFacts.control_fields List.In];tauto).
 have E45818:=mux_value view (81021%num) (81027%num) (81026%num) (81025%num) (match op with DUTALUBitwise64LocalFacts.AndOp=>true|_=>false end)
 ltac:(cbn [DUTALUBitwise64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45824.
 have Control45820:=DUTALUBitwise64LocalFacts.control_value view op (81023%num) (false) Selected ltac:(cbn [DUTALUBitwise64LocalFacts.control_fields List.In];tauto).
 have E45811:=mux_value view (81014%num) (81023%num) (81022%num) (81021%num) (false)
 ltac:(cbn [DUTALUBitwise64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45820.
 have Control45813:=DUTALUBitwise64LocalFacts.control_value view op (81016%num) (false) Selected ltac:(cbn [DUTALUBitwise64LocalFacts.control_fields List.In];tauto).
 have E45741:=mux_value view (80944%num) (81016%num) (81015%num) (81014%num) (false)
 ltac:(cbn [DUTALUBitwise64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45813.
 have Control45637:=DUTALUBitwise64LocalFacts.control_value view op (80840%num) (false) Selected ltac:(cbn [DUTALUBitwise64LocalFacts.control_fields List.In];tauto).
 have E45568:=mux_value view (80771%num) (80840%num) (80945%num) (80944%num) (false)
 ltac:(cbn [DUTALUBitwise64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45637.
 rewrite (output_low view) E45568 E45741 E45811 E45818 E45822 E45825 E45828.
 destruct op;cbn [DUTALUBitwise64LocalFacts.leaf DUTALUBitwise64LocalFacts.calculate] in Leaf |- *;
 rewrite Leaf !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent low_padded;reflexivity.
Qed.
End DUTALUBitwise64LocalOutput.
Print Assumptions DUTALUBitwise64LocalOutput.selected_output.
