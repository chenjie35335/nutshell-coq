From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutFixed Require Import RFPortShiftRef.
Module DUTSLL64Bindings.

Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_17460;lo_module_0_stmt_17481;lo_module_0_stmt_17487;lo_module_0_stmt_17488;lo_module_0_stmt_17498;lo_module_0_stmt_17499;lo_module_0_stmt_17500;lo_module_0_stmt_17501;lo_module_0_stmt_17502;lo_module_0_stmt_17503;lo_module_0_stmt_17504;lo_module_0_stmt_17505;lo_module_0_stmt_17506;lo_module_0_stmt_17507;lo_module_0_stmt_17508;lo_module_0_stmt_17514;lo_module_0_stmt_17519;lo_module_0_stmt_17592;lo_module_0_stmt_17802;lo_module_0_stmt_17483;lo_module_0_stmt_17463;lo_module_0_stmt_17462;lo_module_0_stmt_17464;lo_module_0_stmt_17484;lo_module_0_stmt_17485;lo_module_0_stmt_17471;lo_module_0_stmt_17468;lo_module_0_stmt_17472;lo_module_0_stmt_17466;lo_module_0_stmt_17467;lo_module_0_stmt_17465;lo_module_0_stmt_17474;lo_module_0_stmt_17476;lo_module_0_stmt_17486;lo_module_0_stmt_17489;lo_module_0_stmt_17490;lo_module_0_stmt_17491;lo_module_0_stmt_17512;lo_module_0_stmt_17509;lo_module_0_stmt_17513;lo_module_0_stmt_17581;lo_module_0_stmt_17582;lo_module_0_stmt_17583;lo_module_0_stmt_17584;lo_module_0_stmt_17587;lo_module_0_stmt_17588;lo_module_0_stmt_17589;lo_module_0_stmt_17590;lo_module_0_stmt_17591;lo_module_0_stmt_17455;lo_module_0_stmt_17456;lo_module_0_stmt_17457;lo_module_0_stmt_17453;lo_module_0_stmt_17458;lo_module_0_stmt_17459;lo_module_0_stmt_17493;lo_module_0_stmt_17495;lo_module_0_stmt_17497;lo_module_0_stmt_17473;lo_module_0_stmt_17475;lo_module_0_stmt_17477;lo_module_0_stmt_17478;lo_module_0_stmt_17479;lo_module_0_stmt_17480;lo_module_0_stmt_17482;lo_module_0_stmt_17492;lo_module_0_stmt_17494;lo_module_0_stmt_17496].
Definition positions : seq nat := [::17460;17481;17487;17488;17498;17499;17500;17501;17502;17503;17504;17505;17506;17507;17508;17514;17519;17592;17802;17483;17463;17462;17464;17484;17485;17471;17468;17472;17466;17467;17465;17474;17476;17486;17489;17490;17491;17512;17509;17513;17581;17582;17583;17584;17587;17588;17589;17590;17591;17455;17456;17457;17453;17458;17459;17493;17495;17497;17473;17475;17477;17478;17479;17480;17482;17492;17494;17496].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all DUTALUBitwise64Bindings.x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter_certificate Member).
Qed.
Definition wires : seq (VarOrder.T*fgtyp) := [::(76117%num,Fuint 64);(76116%num,Fuint 64);(76393%num,Fuint 64);(76115%num,Fuint 7);(76112%num,Fuint 39)].

Definition type_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_17483;lo_module_0_stmt_17463;lo_module_0_stmt_17462;lo_module_0_stmt_17464;lo_module_0_stmt_17484;lo_module_0_stmt_17485;lo_module_0_stmt_17460;lo_module_0_stmt_17471;lo_module_0_stmt_17468;lo_module_0_stmt_17472;lo_module_0_stmt_17466;lo_module_0_stmt_17467;lo_module_0_stmt_17465;lo_module_0_stmt_17474;lo_module_0_stmt_17476;lo_module_0_stmt_17486;lo_module_0_stmt_17487;lo_module_0_stmt_17488;lo_module_0_stmt_17489;lo_module_0_stmt_17490;lo_module_0_stmt_17491;lo_module_0_stmt_17512;lo_module_0_stmt_17509;lo_module_0_stmt_17513;lo_module_0_stmt_17581;lo_module_0_stmt_17582;lo_module_0_stmt_17583;lo_module_0_stmt_17584;lo_module_0_stmt_17587;lo_module_0_stmt_17588;lo_module_0_stmt_17589;lo_module_0_stmt_17590;lo_module_0_stmt_17591;lo_module_0_stmt_17455;lo_module_0_stmt_17456;lo_module_0_stmt_17457;lo_module_0_stmt_17453;lo_module_0_stmt_17458;lo_module_0_stmt_17459;lo_module_0_stmt_17493;lo_module_0_stmt_17495;lo_module_0_stmt_17497;lo_module_0_stmt_17499;lo_module_0_stmt_17501;lo_module_0_stmt_17503;lo_module_0_stmt_17505;lo_module_0_stmt_17507;lo_module_0_stmt_17514;lo_module_0_stmt_17481;lo_module_0_stmt_17592;lo_module_0_stmt_17498;lo_module_0_stmt_17500;lo_module_0_stmt_17502;lo_module_0_stmt_17504;lo_module_0_stmt_17506;lo_module_0_stmt_17508;lo_module_0_stmt_17519;lo_module_0_stmt_17473;lo_module_0_stmt_17475;lo_module_0_stmt_17477;lo_module_0_stmt_17478;lo_module_0_stmt_17479;lo_module_0_stmt_17480;lo_module_0_stmt_17482;lo_module_0_stmt_17492;lo_module_0_stmt_17494;lo_module_0_stmt_17496].
Definition type_frontier := wires.
Definition targets64 : seq VarOrder.T := [::76117%num;76116%num;76393%num;81025%num;81041%num;81038%num;81054%num;81052%num;81049%num;81059%num;81067%num;81064%num;81044%num;81034%num;81027%num;80957%num].
Lemma certificate64 : check_type_targets targets64 (Fuint 64) (propagate_node_types type_nodes (frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets65 : seq VarOrder.T := [::81051%num;81048%num;81046%num;81043%num;81040%num;81037%num;81033%num;81026%num;80956%num;80783%num].
Lemma certificate65 : check_type_targets targets65 (Fuint 65) (propagate_node_types type_nodes (frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets4 : seq VarOrder.T := [::81036%num].
Lemma certificate4 : check_type_targets targets4 (Fuint 4) (propagate_node_types type_nodes (frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets1 : seq VarOrder.T := [::81069%num;81066%num;81063%num;81055%num;81053%num;81050%num;81047%num;81045%num;81042%num;81039%num;81035%num;81028%num;80852%num].
Lemma certificate1 : check_type_targets targets1 (Fuint 1) (propagate_node_types type_nodes (frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets7 : seq VarOrder.T := [::76115%num].
Lemma certificate7 : check_type_targets targets7 (Fuint 7) (propagate_node_types type_nodes (frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets6:seq VarOrder.T := [::81057%num;81061%num].
Lemma certificate6:check_type_targets targets6(Fuint 6)(propagate_node_types type_nodes(frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets127:seq VarOrder.T := [::81060%num].
Lemma certificate127:check_type_targets targets127(Fuint 127)(propagate_node_types type_nodes(frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
End DUTSLL64Bindings.
Module DUTSLL64LocalFacts.







Inductive operation := SllOp.
Definition tag(op:operation):nat:=1.
Definition control_nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_17473;lo_module_0_stmt_17475;lo_module_0_stmt_17477;lo_module_0_stmt_17481;lo_module_0_stmt_17492;lo_module_0_stmt_17494;lo_module_0_stmt_17496;lo_module_0_stmt_17498;lo_module_0_stmt_17500;lo_module_0_stmt_17502;lo_module_0_stmt_17504;lo_module_0_stmt_17506;lo_module_0_stmt_17508;lo_module_0_stmt_17519].
Definition frontier op:=[::(76115%num,(Fuint 7,from_nat 7(tag op)))].
Definition control_fields(op:operation):seq(VarOrder.T*bool):=[::(81069%num,false);(81066%num,false);(81063%num,false);(81055%num,true);(81053%num,false);(81050%num,false);(81047%num,false);(81045%num,false);(81042%num,false);(81039%num,false);(81035%num,false);(81028%num,false);(80852%num,false)].
Lemma type_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) DUTSLL64Bindings.type_nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_included : List.Forall (fun st=>List.In st DUTSLL64Bindings.statements) DUTSLL64Bindings.type_nodes.
Proof. unfold DUTSLL64Bindings.type_nodes. repeat (apply List.Forall_cons;[cbn [DUTSLL64Bindings.statements List.In];tauto|]). constructor. Qed.
Lemma control_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) control_nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_included : List.Forall (fun st=>List.In st DUTSLL64Bindings.statements) control_nodes.
Proof. unfold control_nodes. repeat (apply List.Forall_cons;[cbn [DUTSLL64Bindings.statements List.In];tauto|]). constructor. Qed.
Lemma control_certificate op : all (fun field=>NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target field.1 (Fuint 1) [::field.2]
 (NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier op) control_nodes)) (control_fields op)=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Local Opaque FixedNutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp firrtl.LoCircuit.LoCircuit.fit.
Lemma wire_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) DUTSLL64Bindings.wires ->
 TE.vtyp identifier (ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 exact (DUTALUBitwise64WireTypes.field_type view identifier typ Member).
Qed.
Lemma actual_nodes {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) nodes :
 all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true ->
 List.Forall (fun st=>List.In st DUTSLL64Bindings.statements) nodes ->
 List.Forall (NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::] (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)) nodes.
Proof.
 move=> Tags Included. apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Tags Member.
 have InB:=(proj1 (List.Forall_forall _ _) Included) st Member.
 have Pending:=DUTSLL64Bindings.pending st InB. destruct st; try discriminate Tag.
 exact (ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Lemma type_facts {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (ActualFlatEdgeView.view_types view) DUTSLL64Bindings.type_frontier /\
 List.Forall (type_node_equation (ActualFlatEdgeView.view_types view)) DUTSLL64Bindings.type_nodes.
Proof.
 split.
 - apply List.Forall_forall. move=> [id typ] Member. exact (wire_type view id typ Member).
 - apply (formal_node_equations_give_type_equations choices phase [::] (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)).
   exact (actual_nodes view DUTSLL64Bindings.type_nodes type_tags type_included).
Qed.
Lemma type64 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTSLL64Bindings.targets64 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes DUTSLL64Bindings.targets64 (Fuint 64) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTSLL64Bindings.certificate64 identifier Member).
Qed.
Lemma type65 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTSLL64Bindings.targets65 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 65.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes DUTSLL64Bindings.targets65 (Fuint 65) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTSLL64Bindings.certificate65 identifier Member).
Qed.
Lemma type4 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTSLL64Bindings.targets4 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 4.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes DUTSLL64Bindings.targets4 (Fuint 4) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTSLL64Bindings.certificate4 identifier Member).
Qed.
Lemma type1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTSLL64Bindings.targets1 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes DUTSLL64Bindings.targets1 (Fuint 1) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTSLL64Bindings.certificate1 identifier Member).
Qed.
Lemma type7 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTSLL64Bindings.targets7 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 7.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes DUTSLL64Bindings.targets7 (Fuint 7) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTSLL64Bindings.certificate7 identifier Member).
Qed.
Lemma type6 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTSLL64Bindings.targets6 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 6.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes DUTSLL64Bindings.targets6 (Fuint 6) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTSLL64Bindings.certificate6 identifier Member).
Qed.
Lemma type127 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTSLL64Bindings.targets127 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 127.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes DUTSLL64Bindings.targets127 (Fuint 127) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTSLL64Bindings.certificate127 identifier Member).
Qed.
Theorem control_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) op identifier bit :
 Store.acc (76115%num)(ActualRegisterLane.lane_store view)=from_nat 7 (tag op) ->
 List.In (identifier,bit) (control_fields op) -> Store.acc identifier (ActualRegisterLane.lane_store view)=[::bit].
Proof.
 move=> Selected Member.
 have Frontiers:NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)(frontier op).
 { constructor; last constructor. split; last exact Selected.
   apply (type7 view). cbn [DUTSLL64Bindings.targets7 List.In];tauto. }
 have Equations:=actual_nodes view control_nodes control_tags control_included.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (control_certificate op) Member.
 exact (proj2 (NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) Frontiers Equations Check)).
Qed.
End DUTSLL64LocalFacts.
Module DUTSLL64Leaf.




Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTSLL64Bindings.pending;cbn[DUTSLL64Bindings.statements List.In];tauto.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) id expr:
 List.In(@Snode VarOrder.T id expr)DUTSLL64Bindings.statements ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)(@Snode VarOrder.T id expr).
Proof. move=>M. exact(ActualFlatEdgeView.view_nodes view _ _(DUTSLL64Bindings.pending _ M)). Qed.
Lemma type_extra {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) id:
 List.In id [::81068%num;81065%num] ->TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. have[Frontier Equations]:=DUTSLL64LocalFacts.type_facts view.
 exact(checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes [::81068%num;81065%num](Fuint 64)(ActualFlatEdgeView.view_types view)Frontier Equations Logic.eq_refl id Member).
Qed.
Theorem actual_leaf {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76115%num(ActualRegisterLane.lane_store view)=from_nat 7 1 ->
 Store.acc 81054%num(ActualRegisterLane.lane_store view)=ReferenceSLLActualArithmetic.calculate(Store.acc 76117%num(ActualRegisterLane.lane_store view))(Store.acc 76116%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Selected.
 have C54:=DUTSLL64LocalFacts.control_value view DUTSLL64LocalFacts.SllOp 81069%num false Selected ltac:(cbn[DUTSLL64LocalFacts.control_fields List.In];tauto).
 have C51:=DUTSLL64LocalFacts.control_value view DUTSLL64LocalFacts.SllOp 81066%num false Selected ltac:(cbn[DUTSLL64LocalFacts.control_fields List.In];tauto).
 have C48:=DUTSLL64LocalFacts.control_value view DUTSLL64LocalFacts.SllOp 81063%num false Selected ltac:(cbn[DUTSLL64LocalFacts.control_fields List.In];tauto).
 have LT:=DUTSLL64LocalFacts.type64 view 76117%num ltac:(cbn[DUTSLL64Bindings.targets64 List.In];tauto).
 have RT:=DUTSLL64LocalFacts.type64 view 76116%num ltac:(cbn[DUTSLL64Bindings.targets64 List.In];tauto).
 have E0:=equation view 81067%num (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (76117%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E1:=equation view 81064%num (@Emux VarOrder.T (@Eref VarOrder.T (81069%num)) (@Eref VarOrder.T (81068%num)) (@Eref VarOrder.T (81067%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E2:=equation view 81059%num (@Emux VarOrder.T (@Eref VarOrder.T (81066%num)) (@Eref VarOrder.T (81065%num)) (@Eref VarOrder.T (81064%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E3:=equation view 81062%num (@Eprim_unop VarOrder.T (Uextr 4 0) (@Eref VarOrder.T (76116%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E4:=equation view 81061%num (@Eprim_unop VarOrder.T (Uextr 5 0) (@Eref VarOrder.T (76116%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E5:=equation view 81057%num (@Emux VarOrder.T (@Eref VarOrder.T (81063%num)) (@Eref VarOrder.T (81062%num)) (@Eref VarOrder.T (81061%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E6:=equation view 81060%num (@Eprim_binop VarOrder.T Bdshl (@Eref VarOrder.T (81059%num)) (@Eref VarOrder.T (81057%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E7:=equation view 81054%num (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (81060%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T5 V5]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E5 Logic.eq_refl.
 have[T6 V6]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E6 Logic.eq_refl.
 have[T7 V7]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E7 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite ?LT in T0,V0.
 change(Store.acc 81067%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 76117%num(ActualRegisterLane.lane_store view))))in V0.
 have Extract:forall n word,extract n 0 word=low n.+1 word by move=>n word;rewrite -(@low_as_extract n.+1 word Logic.eq_refl).
 rewrite Extract dut_fit_uint_low low_low in V0;last reflexivity.
 have T53:=type_extra view 81068%num ltac:(cbn[List.In];tauto).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V1. cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite T53 T0 in T1,V1.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C54 in V1. cbn -[LoCircuit.LoCircuit.fit zext]in V1. rewrite zext0 V0 dut_fit_uint_low low_low in V1;last reflexivity.
 have T50:=type_extra view 81065%num ltac:(cbn[List.In];tauto).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V2. cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite T50 T1 in T2,V2.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C51 in V2. cbn -[LoCircuit.LoCircuit.fit zext]in V2. rewrite zext0 V1 dut_fit_uint_low low_low in V2;last reflexivity.
 cbn[LoFirrtl.type_of_fexpr]in T3,V3,T4,V4. rewrite ?RT in T3,V3,T4,V4.
 change(Store.acc 81061%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(extract 5 0(Store.acc 76116%num(ActualRegisterLane.lane_store view))))in V4.
 rewrite Extract dut_fit_uint_low low_low in V4;last reflexivity.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V5. cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite T3 T4 in T5,V5.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C48 in V5. cbn -[LoCircuit.LoCircuit.fit zext]in V5. rewrite zext0 V4 dut_fit_uint_low low_low in V5;last reflexivity.
 rewrite LoExpressionFacts.value_binary in V6. cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite T2 T5 in T6,V6.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V2 V5 in V6.
 cbn[LoFirrtl.type_of_fexpr]in V7. rewrite ?T6 in V7.
 change(Store.acc 81054%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 81060%num(ActualRegisterLane.lane_store view))))in V7.
 rewrite V7 Extract V6 !dut_fit_uint_low !low_low;try reflexivity.
 all: repeat constructor.
Qed.
End DUTSLL64Leaf.
Module DUTSLL64Output.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp LoCircuit.LoCircuit.fit.
Ltac member := apply DUTSLL64Bindings.pending;cbn [DUTSLL64Bindings.statements List.In];tauto.
Ltac type64 := apply DUTSLL64LocalFacts.type64;cbn [DUTSLL64Bindings.targets64 List.In];tauto.
Lemma adder_type {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 TE.vtyp 81006%num(ActualFlatEdgeView.view_types view)=Fuint 65.
Proof.
 have[Frontier Equations]:=DUTSLL64LocalFacts.type_facts view.
 exact(checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes [::81006%num](Fuint 65)(ActualFlatEdgeView.view_types view)Frontier Equations Logic.eq_refl 81006%num(or_introl Logic.eq_refl)).
Qed.
Ltac type65:=first[apply adder_type|apply DUTSLL64LocalFacts.type65;cbn[DUTSLL64Bindings.targets65 List.In];tauto].
Lemma mux_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) sink control left right bit :
 List.In (@Snode VarOrder.T sink (@Emux VarOrder.T (@Eref VarOrder.T control) (@Eref VarOrder.T left) (@Eref VarOrder.T right))) DUTSLL64Bindings.statements ->
 TE.vtyp left (ActualFlatEdgeView.view_types view)=Fuint 64 -> TE.vtyp right (ActualFlatEdgeView.view_types view)=Fuint 65 ->
 Store.acc control (ActualRegisterLane.lane_store view)=[::bit] ->
 Store.acc sink (ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)
 (if bit then zext 1 (Store.acc left (ActualRegisterLane.lane_store view)) else Store.acc right (ActualRegisterLane.lane_store view)).
Proof.
 move=> Member Left Right Control.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ sink _ (ActualFlatEdgeView.view_nodes view sink _ (DUTSLL64Bindings.pending _ Member)) erefl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite Left Right Control in Value.
 destruct bit;cbn -[LoCircuit.LoCircuit.fit zext] in Value;rewrite ?zext0 in Value;exact Value.
Qed.
Lemma output_low {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (76393%num)(ActualRegisterLane.lane_store view)=low 64 (Store.acc (80783%num)(ActualRegisterLane.lane_store view)).
Proof.
 have [word [Value Sink]]:=ActualFlatEdgeView.view_connections view (76393%num)
 (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (80783%num))) ltac:(member).
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (80783%num))) choices phase [::]
 (LoFormalExpr.LoFormalExpr.ConnectionBody (76393%num))(ActualRegisterLane.lane_store view)(ActualFlatEdgeView.view_types view) erefl) in Value.
 have Equal:=Some_inj Value. subst word.
 change (Store.acc (76393%num)(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(TE.vtyp (76393%num)(ActualFlatEdgeView.view_types view))
 (extract 63 0(Store.acc (80783%num)(ActualRegisterLane.lane_store view)))) in Sink.
 have Typ:TE.vtyp (76393%num)(ActualFlatEdgeView.view_types view)=Fuint 64 by type64.
 rewrite Typ ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in Sink.
 have Extract:extract 63 0(Store.acc (80783%num)(ActualRegisterLane.lane_store view))=low 64(Store.acc (80783%num)(ActualRegisterLane.lane_store view)).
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
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76115%num(ActualRegisterLane.lane_store view)=from_nat 7 1 ->
 Store.acc 76393%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(ReferenceSLLActualArithmetic.calculate(Store.acc 76117%num(ActualRegisterLane.lane_store view))(Store.acc 76116%num(ActualRegisterLane.lane_store view))).
Proof.
 move=>Selected.
 have Leaf:=DUTSLL64Leaf.actual_leaf view Selected.
 have LeafFit:Store.acc 81054%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(ReferenceSLLActualArithmetic.calculate(Store.acc 76117%num(ActualRegisterLane.lane_store view))(Store.acc 76116%num(ActualRegisterLane.lane_store view))).
 { rewrite Leaf ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /ReferenceSLLActualArithmetic.calculate low_low;reflexivity. }
 have Control45840:=DUTSLL64LocalFacts.control_value view DUTSLL64LocalFacts.SllOp 81055%num true Selected ltac:(cbn[DUTSLL64LocalFacts.control_fields List.In];tauto).
 have E45836:=mux_value view 81051%num 81055%num 81054%num 81006%num true ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45840.
 have Control45838:=DUTSLL64LocalFacts.control_value view DUTSLL64LocalFacts.SllOp 81053%num false Selected ltac:(cbn[DUTSLL64LocalFacts.control_fields List.In];tauto).
 have E45833:=mux_value view 81048%num 81053%num 81052%num 81051%num false ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45838.
 have Control45835:=DUTSLL64LocalFacts.control_value view DUTSLL64LocalFacts.SllOp 81050%num false Selected ltac:(cbn[DUTSLL64LocalFacts.control_fields List.In];tauto).
 have E45831:=mux_value view 81046%num 81050%num 81049%num 81048%num false ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45835.
 have Control45832:=DUTSLL64LocalFacts.control_value view DUTSLL64LocalFacts.SllOp (81047%num) false Selected ltac:(cbn [DUTSLL64LocalFacts.control_fields List.In];tauto).
 have E45828:=mux_value view (81043%num) (81047%num) (81025%num) (81046%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45832.
 have Control45830:=DUTSLL64LocalFacts.control_value view DUTSLL64LocalFacts.SllOp (81045%num) (false) Selected ltac:(cbn [DUTSLL64LocalFacts.control_fields List.In];tauto).
 have E45825:=mux_value view (81040%num) (81045%num) (81044%num) (81043%num) (false)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45830.
 have Control45827:=DUTSLL64LocalFacts.control_value view DUTSLL64LocalFacts.SllOp (81042%num) false Selected ltac:(cbn [DUTSLL64LocalFacts.control_fields List.In];tauto).
 have E45822:=mux_value view (81037%num) (81042%num) (81041%num) (81040%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45827.
 have Control45824:=DUTSLL64LocalFacts.control_value view DUTSLL64LocalFacts.SllOp (81039%num) false Selected ltac:(cbn [DUTSLL64LocalFacts.control_fields List.In];tauto).
 have E45818:=mux_value view (81033%num) (81039%num) (81038%num) (81037%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45824.
 have Control45820:=DUTSLL64LocalFacts.control_value view DUTSLL64LocalFacts.SllOp (81035%num) (false) Selected ltac:(cbn [DUTSLL64LocalFacts.control_fields List.In];tauto).
 have E45811:=mux_value view (81026%num) (81035%num) (81034%num) (81033%num) (false)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45820.
 have Control45813:=DUTSLL64LocalFacts.control_value view DUTSLL64LocalFacts.SllOp (81028%num) (false) Selected ltac:(cbn [DUTSLL64LocalFacts.control_fields List.In];tauto).
 have E45741:=mux_value view (80956%num) (81028%num) (81027%num) (81026%num) (false)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45813.
 have Control45637:=DUTSLL64LocalFacts.control_value view DUTSLL64LocalFacts.SllOp (80852%num) (false) Selected ltac:(cbn [DUTSLL64LocalFacts.control_fields List.In];tauto).
 have E45568:=mux_value view (80783%num) (80852%num) (80957%num) (80956%num) (false)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45637.
 rewrite(output_low view)E45568 E45741 E45811 E45818 E45822 E45825 E45828 E45831 E45833 E45836 LeafFit.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent low_padded;reflexivity.
Qed.
End DUTSLL64Output.
Module DUTSRL64LocalFacts.







Inductive operation := SrlOp.
Definition tag(op:operation):nat:=5.
Definition control_nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_17473;lo_module_0_stmt_17475;lo_module_0_stmt_17477;lo_module_0_stmt_17481;lo_module_0_stmt_17492;lo_module_0_stmt_17494;lo_module_0_stmt_17496;lo_module_0_stmt_17498;lo_module_0_stmt_17500;lo_module_0_stmt_17502;lo_module_0_stmt_17504;lo_module_0_stmt_17506;lo_module_0_stmt_17508;lo_module_0_stmt_17519].
Definition frontier op:=[::(76115%num,(Fuint 7,from_nat 7(tag op)))].
Definition control_fields(op:operation):seq(VarOrder.T*bool):=[::(81069%num,false);(81066%num,false);(81063%num,false);(81055%num,false);(81053%num,false);(81050%num,false);(81047%num,false);(81045%num,true);(81042%num,false);(81039%num,false);(81035%num,false);(81028%num,false);(80852%num,false)].
Lemma type_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) DUTSLL64Bindings.type_nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_included : List.Forall (fun st=>List.In st DUTSLL64Bindings.statements) DUTSLL64Bindings.type_nodes.
Proof. unfold DUTSLL64Bindings.type_nodes. repeat (apply List.Forall_cons;[cbn [DUTSLL64Bindings.statements List.In];tauto|]). constructor. Qed.
Lemma control_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) control_nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_included : List.Forall (fun st=>List.In st DUTSLL64Bindings.statements) control_nodes.
Proof. unfold control_nodes. repeat (apply List.Forall_cons;[cbn [DUTSLL64Bindings.statements List.In];tauto|]). constructor. Qed.
Lemma control_certificate op : all (fun field=>NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target field.1 (Fuint 1) [::field.2]
 (NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier op) control_nodes)) (control_fields op)=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Local Opaque FixedNutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp firrtl.LoCircuit.LoCircuit.fit.
Lemma wire_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) DUTSLL64Bindings.wires ->
 TE.vtyp identifier (ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 exact (DUTALUBitwise64WireTypes.field_type view identifier typ Member).
Qed.
Lemma actual_nodes {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) nodes :
 all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true ->
 List.Forall (fun st=>List.In st DUTSLL64Bindings.statements) nodes ->
 List.Forall (NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::] (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)) nodes.
Proof.
 move=> Tags Included. apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Tags Member.
 have InB:=(proj1 (List.Forall_forall _ _) Included) st Member.
 have Pending:=DUTSLL64Bindings.pending st InB. destruct st; try discriminate Tag.
 exact (ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Lemma type_facts {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (ActualFlatEdgeView.view_types view) DUTSLL64Bindings.type_frontier /\
 List.Forall (type_node_equation (ActualFlatEdgeView.view_types view)) DUTSLL64Bindings.type_nodes.
Proof.
 split.
 - apply List.Forall_forall. move=> [id typ] Member. exact (wire_type view id typ Member).
 - apply (formal_node_equations_give_type_equations choices phase [::] (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)).
   exact (actual_nodes view DUTSLL64Bindings.type_nodes type_tags type_included).
Qed.
Lemma type64 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTSLL64Bindings.targets64 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes DUTSLL64Bindings.targets64 (Fuint 64) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTSLL64Bindings.certificate64 identifier Member).
Qed.
Lemma type65 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTSLL64Bindings.targets65 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 65.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes DUTSLL64Bindings.targets65 (Fuint 65) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTSLL64Bindings.certificate65 identifier Member).
Qed.
Lemma type4 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTSLL64Bindings.targets4 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 4.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes DUTSLL64Bindings.targets4 (Fuint 4) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTSLL64Bindings.certificate4 identifier Member).
Qed.
Lemma type1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTSLL64Bindings.targets1 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes DUTSLL64Bindings.targets1 (Fuint 1) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTSLL64Bindings.certificate1 identifier Member).
Qed.
Lemma type7 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTSLL64Bindings.targets7 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 7.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes DUTSLL64Bindings.targets7 (Fuint 7) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTSLL64Bindings.certificate7 identifier Member).
Qed.
Lemma type6 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTSLL64Bindings.targets6 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 6.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes DUTSLL64Bindings.targets6 (Fuint 6) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTSLL64Bindings.certificate6 identifier Member).
Qed.
Lemma type127 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTSLL64Bindings.targets127 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 127.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes DUTSLL64Bindings.targets127 (Fuint 127) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTSLL64Bindings.certificate127 identifier Member).
Qed.
Theorem control_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) op identifier bit :
 Store.acc (76115%num)(ActualRegisterLane.lane_store view)=from_nat 7 (tag op) ->
 List.In (identifier,bit) (control_fields op) -> Store.acc identifier (ActualRegisterLane.lane_store view)=[::bit].
Proof.
 move=> Selected Member.
 have Frontiers:NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)(frontier op).
 { constructor; last constructor. split; last exact Selected.
   apply (type7 view). cbn [DUTSLL64Bindings.targets7 List.In];tauto. }
 have Equations:=actual_nodes view control_nodes control_tags control_included.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (control_certificate op) Member.
 exact (proj2 (NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) Frontiers Equations Check)).
Qed.
End DUTSRL64LocalFacts.
Module DUTSRL64Leaf.




Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTSLL64Bindings.pending;cbn[DUTSLL64Bindings.statements List.In];tauto.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) id expr:
 List.In(@Snode VarOrder.T id expr)DUTSLL64Bindings.statements ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)(@Snode VarOrder.T id expr).
Proof. move=>M. exact(ActualFlatEdgeView.view_nodes view _ _(DUTSLL64Bindings.pending _ M)). Qed.
Lemma type_extra {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) id:
 List.In id [::81068%num;81065%num] ->TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. have[Frontier Equations]:=DUTSRL64LocalFacts.type_facts view.
 exact(checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes [::81068%num;81065%num](Fuint 64)(ActualFlatEdgeView.view_types view)Frontier Equations Logic.eq_refl id Member).
Qed.
Theorem actual_leaf {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76115%num(ActualRegisterLane.lane_store view)=from_nat 7 5 ->
 Store.acc 81044%num(ActualRegisterLane.lane_store view)=ReferenceSRLActualArithmetic.calculate(Store.acc 76117%num(ActualRegisterLane.lane_store view))(Store.acc 76116%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Selected.
 have C54:=DUTSRL64LocalFacts.control_value view DUTSRL64LocalFacts.SrlOp 81069%num false Selected ltac:(cbn[DUTSRL64LocalFacts.control_fields List.In];tauto).
 have C51:=DUTSRL64LocalFacts.control_value view DUTSRL64LocalFacts.SrlOp 81066%num false Selected ltac:(cbn[DUTSRL64LocalFacts.control_fields List.In];tauto).
 have C48:=DUTSRL64LocalFacts.control_value view DUTSRL64LocalFacts.SrlOp 81063%num false Selected ltac:(cbn[DUTSRL64LocalFacts.control_fields List.In];tauto).
 have LT:=DUTSRL64LocalFacts.type64 view 76117%num ltac:(cbn[DUTSLL64Bindings.targets64 List.In];tauto).
 have RT:=DUTSRL64LocalFacts.type64 view 76116%num ltac:(cbn[DUTSLL64Bindings.targets64 List.In];tauto).
 have E0:=equation view 81067%num (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (76117%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E1:=equation view 81064%num (@Emux VarOrder.T (@Eref VarOrder.T (81069%num)) (@Eref VarOrder.T (81068%num)) (@Eref VarOrder.T (81067%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E2:=equation view 81059%num (@Emux VarOrder.T (@Eref VarOrder.T (81066%num)) (@Eref VarOrder.T (81065%num)) (@Eref VarOrder.T (81064%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E3:=equation view 81062%num (@Eprim_unop VarOrder.T (Uextr 4 0) (@Eref VarOrder.T (76116%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E4:=equation view 81061%num (@Eprim_unop VarOrder.T (Uextr 5 0) (@Eref VarOrder.T (76116%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E5:=equation view 81057%num (@Emux VarOrder.T (@Eref VarOrder.T (81063%num)) (@Eref VarOrder.T (81062%num)) (@Eref VarOrder.T (81061%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E6:=equation view 81044%num (@Eprim_binop VarOrder.T Bdshr (@Eref VarOrder.T 81059%num)(@Eref VarOrder.T 81057%num))ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T5 V5]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E5 Logic.eq_refl.
 have[T6 V6]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E6 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite ?LT in T0,V0.
 change(Store.acc 81067%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 76117%num(ActualRegisterLane.lane_store view))))in V0.
 have Extract:forall n word,extract n 0 word=low n.+1 word by move=>n word;rewrite -(@low_as_extract n.+1 word Logic.eq_refl).
 rewrite Extract dut_fit_uint_low low_low in V0;last reflexivity.
 have T53:=type_extra view 81068%num ltac:(cbn[List.In];tauto).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V1. cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite T53 T0 in T1,V1.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C54 in V1. cbn -[LoCircuit.LoCircuit.fit zext]in V1. rewrite zext0 V0 dut_fit_uint_low low_low in V1;last reflexivity.
 have T50:=type_extra view 81065%num ltac:(cbn[List.In];tauto).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V2. cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite T50 T1 in T2,V2.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C51 in V2. cbn -[LoCircuit.LoCircuit.fit zext]in V2. rewrite zext0 V1 dut_fit_uint_low low_low in V2;last reflexivity.
 cbn[LoFirrtl.type_of_fexpr]in T3,V3,T4,V4. rewrite ?RT in T3,V3,T4,V4.
 change(Store.acc 81061%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(extract 5 0(Store.acc 76116%num(ActualRegisterLane.lane_store view))))in V4.
 rewrite Extract dut_fit_uint_low low_low in V4;last reflexivity.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V5. cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite T3 T4 in T5,V5.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C48 in V5. cbn -[LoCircuit.LoCircuit.fit zext]in V5. rewrite zext0 V4 dut_fit_uint_low low_low in V5;last reflexivity.
 rewrite LoExpressionFacts.value_binary in V6. cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite T2 T5 in T6,V6.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V2 V5 in V6.
 rewrite V6 dut_fit_uint_low. reflexivity.
Qed.

End DUTSRL64Leaf.
Module DUTSRL64Output.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp LoCircuit.LoCircuit.fit.
Ltac member := apply DUTSLL64Bindings.pending;cbn [DUTSLL64Bindings.statements List.In];tauto.
Ltac type64 := apply DUTSRL64LocalFacts.type64;cbn [DUTSLL64Bindings.targets64 List.In];tauto.
Lemma adder_type {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 TE.vtyp 81006%num(ActualFlatEdgeView.view_types view)=Fuint 65.
Proof.
 have[Frontier Equations]:=DUTSRL64LocalFacts.type_facts view.
 exact(checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes [::81006%num](Fuint 65)(ActualFlatEdgeView.view_types view)Frontier Equations Logic.eq_refl 81006%num(or_introl Logic.eq_refl)).
Qed.
Ltac type65:=first[apply adder_type|apply DUTSRL64LocalFacts.type65;cbn[DUTSLL64Bindings.targets65 List.In];tauto].
Lemma mux_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) sink control left right bit :
 List.In (@Snode VarOrder.T sink (@Emux VarOrder.T (@Eref VarOrder.T control) (@Eref VarOrder.T left) (@Eref VarOrder.T right))) DUTSLL64Bindings.statements ->
 TE.vtyp left (ActualFlatEdgeView.view_types view)=Fuint 64 -> TE.vtyp right (ActualFlatEdgeView.view_types view)=Fuint 65 ->
 Store.acc control (ActualRegisterLane.lane_store view)=[::bit] ->
 Store.acc sink (ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)
 (if bit then zext 1 (Store.acc left (ActualRegisterLane.lane_store view)) else Store.acc right (ActualRegisterLane.lane_store view)).
Proof.
 move=> Member Left Right Control.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ sink _ (ActualFlatEdgeView.view_nodes view sink _ (DUTSLL64Bindings.pending _ Member)) erefl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite Left Right Control in Value.
 destruct bit;cbn -[LoCircuit.LoCircuit.fit zext] in Value;rewrite ?zext0 in Value;exact Value.
Qed.
Lemma output_low {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (76393%num)(ActualRegisterLane.lane_store view)=low 64 (Store.acc (80783%num)(ActualRegisterLane.lane_store view)).
Proof.
 have [word [Value Sink]]:=ActualFlatEdgeView.view_connections view (76393%num)
 (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (80783%num))) ltac:(member).
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (80783%num))) choices phase [::]
 (LoFormalExpr.LoFormalExpr.ConnectionBody (76393%num))(ActualRegisterLane.lane_store view)(ActualFlatEdgeView.view_types view) erefl) in Value.
 have Equal:=Some_inj Value. subst word.
 change (Store.acc (76393%num)(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(TE.vtyp (76393%num)(ActualFlatEdgeView.view_types view))
 (extract 63 0(Store.acc (80783%num)(ActualRegisterLane.lane_store view)))) in Sink.
 have Typ:TE.vtyp (76393%num)(ActualFlatEdgeView.view_types view)=Fuint 64 by type64.
 rewrite Typ ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in Sink.
 have Extract:extract 63 0(Store.acc (80783%num)(ActualRegisterLane.lane_store view))=low 64(Store.acc (80783%num)(ActualRegisterLane.lane_store view)).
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
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76115%num(ActualRegisterLane.lane_store view)=from_nat 7 5 ->
 Store.acc 76393%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(ReferenceSRLActualArithmetic.calculate(Store.acc 76117%num(ActualRegisterLane.lane_store view))(Store.acc 76116%num(ActualRegisterLane.lane_store view))).
Proof.
 move=>Selected.
 have Leaf:=DUTSRL64Leaf.actual_leaf view Selected.
 have LeafFit:Store.acc 81044%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(ReferenceSRLActualArithmetic.calculate(Store.acc 76117%num(ActualRegisterLane.lane_store view))(Store.acc 76116%num(ActualRegisterLane.lane_store view))).
 { rewrite Leaf ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /ReferenceSRLActualArithmetic.calculate low_low;reflexivity. }
 have Control45832:=DUTSRL64LocalFacts.control_value view DUTSRL64LocalFacts.SrlOp (81047%num) false Selected ltac:(cbn [DUTSRL64LocalFacts.control_fields List.In];tauto).
 have E45828:=mux_value view (81043%num) (81047%num) (81025%num) (81046%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45832.
 have Control45830:=DUTSRL64LocalFacts.control_value view DUTSRL64LocalFacts.SrlOp (81045%num) (true) Selected ltac:(cbn [DUTSRL64LocalFacts.control_fields List.In];tauto).
 have E45825:=mux_value view (81040%num) (81045%num) (81044%num) (81043%num) (true)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45830.
 have Control45827:=DUTSRL64LocalFacts.control_value view DUTSRL64LocalFacts.SrlOp (81042%num) false Selected ltac:(cbn [DUTSRL64LocalFacts.control_fields List.In];tauto).
 have E45822:=mux_value view (81037%num) (81042%num) (81041%num) (81040%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45827.
 have Control45824:=DUTSRL64LocalFacts.control_value view DUTSRL64LocalFacts.SrlOp (81039%num) false Selected ltac:(cbn [DUTSRL64LocalFacts.control_fields List.In];tauto).
 have E45818:=mux_value view (81033%num) (81039%num) (81038%num) (81037%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45824.
 have Control45820:=DUTSRL64LocalFacts.control_value view DUTSRL64LocalFacts.SrlOp (81035%num) (false) Selected ltac:(cbn [DUTSRL64LocalFacts.control_fields List.In];tauto).
 have E45811:=mux_value view (81026%num) (81035%num) (81034%num) (81033%num) (false)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45820.
 have Control45813:=DUTSRL64LocalFacts.control_value view DUTSRL64LocalFacts.SrlOp (81028%num) (false) Selected ltac:(cbn [DUTSRL64LocalFacts.control_fields List.In];tauto).
 have E45741:=mux_value view (80956%num) (81028%num) (81027%num) (81026%num) (false)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45813.
 have Control45637:=DUTSRL64LocalFacts.control_value view DUTSRL64LocalFacts.SrlOp (80852%num) (false) Selected ltac:(cbn [DUTSRL64LocalFacts.control_fields List.In];tauto).
 have E45568:=mux_value view (80783%num) (80852%num) (80957%num) (80956%num) (false)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45637.
 rewrite(output_low view)E45568 E45741 E45811 E45818 E45822 E45825 LeafFit.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent low_padded;reflexivity.
Qed.
End DUTSRL64Output.
Module DUTSRA64LocalFacts.







Inductive operation := SraOp.
Definition tag(op:operation):nat:=13.
Definition control_nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_17473;lo_module_0_stmt_17475;lo_module_0_stmt_17477;lo_module_0_stmt_17481;lo_module_0_stmt_17492;lo_module_0_stmt_17494;lo_module_0_stmt_17496;lo_module_0_stmt_17498;lo_module_0_stmt_17500;lo_module_0_stmt_17502;lo_module_0_stmt_17504;lo_module_0_stmt_17506;lo_module_0_stmt_17508;lo_module_0_stmt_17519].
Definition frontier op:=[::(76115%num,(Fuint 7,from_nat 7(tag op)))].
Definition control_fields(op:operation):seq(VarOrder.T*bool):=[::(81069%num,false);(81066%num,false);(81063%num,false);(81055%num,false);(81053%num,false);(81050%num,false);(81047%num,false);(81045%num,false);(81042%num,false);(81039%num,false);(81035%num,true);(81028%num,false);(80852%num,false)].
Lemma type_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) DUTSLL64Bindings.type_nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_included : List.Forall (fun st=>List.In st DUTSLL64Bindings.statements) DUTSLL64Bindings.type_nodes.
Proof. unfold DUTSLL64Bindings.type_nodes. repeat (apply List.Forall_cons;[cbn [DUTSLL64Bindings.statements List.In];tauto|]). constructor. Qed.
Lemma control_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) control_nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_included : List.Forall (fun st=>List.In st DUTSLL64Bindings.statements) control_nodes.
Proof. unfold control_nodes. repeat (apply List.Forall_cons;[cbn [DUTSLL64Bindings.statements List.In];tauto|]). constructor. Qed.
Lemma control_certificate op : all (fun field=>NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target field.1 (Fuint 1) [::field.2]
 (NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier op) control_nodes)) (control_fields op)=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Local Opaque FixedNutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp firrtl.LoCircuit.LoCircuit.fit.
Lemma wire_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) DUTSLL64Bindings.wires ->
 TE.vtyp identifier (ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 exact (DUTALUBitwise64WireTypes.field_type view identifier typ Member).
Qed.
Lemma actual_nodes {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) nodes :
 all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true ->
 List.Forall (fun st=>List.In st DUTSLL64Bindings.statements) nodes ->
 List.Forall (NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::] (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)) nodes.
Proof.
 move=> Tags Included. apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Tags Member.
 have InB:=(proj1 (List.Forall_forall _ _) Included) st Member.
 have Pending:=DUTSLL64Bindings.pending st InB. destruct st; try discriminate Tag.
 exact (ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Lemma type_facts {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (ActualFlatEdgeView.view_types view) DUTSLL64Bindings.type_frontier /\
 List.Forall (type_node_equation (ActualFlatEdgeView.view_types view)) DUTSLL64Bindings.type_nodes.
Proof.
 split.
 - apply List.Forall_forall. move=> [id typ] Member. exact (wire_type view id typ Member).
 - apply (formal_node_equations_give_type_equations choices phase [::] (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)).
   exact (actual_nodes view DUTSLL64Bindings.type_nodes type_tags type_included).
Qed.
Lemma type64 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTSLL64Bindings.targets64 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes DUTSLL64Bindings.targets64 (Fuint 64) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTSLL64Bindings.certificate64 identifier Member).
Qed.
Lemma type65 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTSLL64Bindings.targets65 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 65.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes DUTSLL64Bindings.targets65 (Fuint 65) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTSLL64Bindings.certificate65 identifier Member).
Qed.
Lemma type4 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTSLL64Bindings.targets4 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 4.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes DUTSLL64Bindings.targets4 (Fuint 4) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTSLL64Bindings.certificate4 identifier Member).
Qed.
Lemma type1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTSLL64Bindings.targets1 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes DUTSLL64Bindings.targets1 (Fuint 1) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTSLL64Bindings.certificate1 identifier Member).
Qed.
Lemma type7 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTSLL64Bindings.targets7 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 7.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes DUTSLL64Bindings.targets7 (Fuint 7) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTSLL64Bindings.certificate7 identifier Member).
Qed.
Lemma type6 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTSLL64Bindings.targets6 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 6.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes DUTSLL64Bindings.targets6 (Fuint 6) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTSLL64Bindings.certificate6 identifier Member).
Qed.
Lemma type127 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTSLL64Bindings.targets127 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 127.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes DUTSLL64Bindings.targets127 (Fuint 127) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTSLL64Bindings.certificate127 identifier Member).
Qed.
Theorem control_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) op identifier bit :
 Store.acc (76115%num)(ActualRegisterLane.lane_store view)=from_nat 7 (tag op) ->
 List.In (identifier,bit) (control_fields op) -> Store.acc identifier (ActualRegisterLane.lane_store view)=[::bit].
Proof.
 move=> Selected Member.
 have Frontiers:NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)(frontier op).
 { constructor; last constructor. split; last exact Selected.
   apply (type7 view). cbn [DUTSLL64Bindings.targets7 List.In];tauto. }
 have Equations:=actual_nodes view control_nodes control_tags control_included.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (control_certificate op) Member.
 exact (proj2 (NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) Frontiers Equations Check)).
Qed.
End DUTSRA64LocalFacts.
Module DUTSRA64Leaf.





Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTSLL64Bindings.pending;cbn[DUTSLL64Bindings.statements List.In];tauto.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) id expr:
 List.In(@Snode VarOrder.T id expr)DUTSLL64Bindings.statements ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)(@Snode VarOrder.T id expr).
Proof. move=>M. exact(ActualFlatEdgeView.view_nodes view _ _(DUTSLL64Bindings.pending _ M)). Qed.
Lemma type_extra {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) id:
 List.In id [::81068%num;81065%num] ->TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. have[Frontier Equations]:=DUTSRA64LocalFacts.type_facts view.
 exact(checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes [::81068%num;81065%num](Fuint 64)(ActualFlatEdgeView.view_types view)Frontier Equations Logic.eq_refl id Member).
Qed.
Theorem actual_leaf {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76115%num(ActualRegisterLane.lane_store view)=from_nat 7 13 ->
 Store.acc 81034%num(ActualRegisterLane.lane_store view)=ReferenceSRAActualArithmetic.calculate(Store.acc 76117%num(ActualRegisterLane.lane_store view))(Store.acc 76116%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Selected.
 have C54:=DUTSRA64LocalFacts.control_value view DUTSRA64LocalFacts.SraOp 81069%num false Selected ltac:(cbn[DUTSRA64LocalFacts.control_fields List.In];tauto).
 have C51:=DUTSRA64LocalFacts.control_value view DUTSRA64LocalFacts.SraOp 81066%num false Selected ltac:(cbn[DUTSRA64LocalFacts.control_fields List.In];tauto).
 have C48:=DUTSRA64LocalFacts.control_value view DUTSRA64LocalFacts.SraOp 81063%num false Selected ltac:(cbn[DUTSRA64LocalFacts.control_fields List.In];tauto).
 have LT:=DUTSRA64LocalFacts.type64 view 76117%num ltac:(cbn[DUTSLL64Bindings.targets64 List.In];tauto).
 have RT:=DUTSRA64LocalFacts.type64 view 76116%num ltac:(cbn[DUTSLL64Bindings.targets64 List.In];tauto).
 have E0:=equation view 81067%num (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (76117%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E1:=equation view 81064%num (@Emux VarOrder.T (@Eref VarOrder.T (81069%num)) (@Eref VarOrder.T (81068%num)) (@Eref VarOrder.T (81067%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E2:=equation view 81059%num (@Emux VarOrder.T (@Eref VarOrder.T (81066%num)) (@Eref VarOrder.T (81065%num)) (@Eref VarOrder.T (81064%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E3:=equation view 81062%num (@Eprim_unop VarOrder.T (Uextr 4 0) (@Eref VarOrder.T (76116%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E4:=equation view 81061%num (@Eprim_unop VarOrder.T (Uextr 5 0) (@Eref VarOrder.T (76116%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E5:=equation view 81057%num (@Emux VarOrder.T (@Eref VarOrder.T (81063%num)) (@Eref VarOrder.T (81062%num)) (@Eref VarOrder.T (81061%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E6:=equation view 81058%num (@Ecast VarOrder.T AsSInt (@Eref VarOrder.T (81059%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E7:=equation view 81056%num (@Eprim_binop VarOrder.T Bdshr (@Eref VarOrder.T (81058%num)) (@Eref VarOrder.T (81057%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E8:=equation view 81034%num (@Ecast VarOrder.T AsUInt (@Eref VarOrder.T (81056%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T5 V5]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E5 Logic.eq_refl.
 have[T6 V6]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E6 Logic.eq_refl.
 have[T7 V7]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E7 Logic.eq_refl.
 have[T8 V8]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E8 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite ?LT in T0,V0.
 change(Store.acc 81067%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 76117%num(ActualRegisterLane.lane_store view))))in V0.
 have Extract:forall n word,extract n 0 word=low n.+1 word by move=>n word;rewrite -(@low_as_extract n.+1 word Logic.eq_refl).
 rewrite Extract dut_fit_uint_low low_low in V0;last reflexivity.
 have T53:=type_extra view 81068%num ltac:(cbn[List.In];tauto).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V1. cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite T53 T0 in T1,V1.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C54 in V1. cbn -[LoCircuit.LoCircuit.fit zext]in V1. rewrite zext0 V0 dut_fit_uint_low low_low in V1;last reflexivity.
 have T50:=type_extra view 81065%num ltac:(cbn[List.In];tauto).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V2. cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite T50 T1 in T2,V2.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C51 in V2. cbn -[LoCircuit.LoCircuit.fit zext]in V2. rewrite zext0 V1 dut_fit_uint_low low_low in V2;last reflexivity.
 cbn[LoFirrtl.type_of_fexpr]in T3,V3,T4,V4. rewrite ?RT in T3,V3,T4,V4.
 change(Store.acc 81061%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(extract 5 0(Store.acc 76116%num(ActualRegisterLane.lane_store view))))in V4.
 rewrite Extract dut_fit_uint_low low_low in V4;last reflexivity.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V5. cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite T3 T4 in T5,V5.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C48 in V5. cbn -[LoCircuit.LoCircuit.fit zext]in V5. rewrite zext0 V4 dut_fit_uint_low low_low in V5;last reflexivity.
 cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite T2 in T6,V6.
 change(Store.acc 81058%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc 81059%num(ActualRegisterLane.lane_store view)))in V6.
 rewrite V2(NutProof.SignedShift64Facts.SignedShift64Facts.fit_signed64 _ (size_low _ _))in V6.
 rewrite LoExpressionFacts.value_binary in V7. cbn[LoFirrtl.type_of_fexpr]in T7,V7. rewrite T6 T5 in T7,V7.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V6 V5 in V7.
 change(Store.acc 81056%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(NutProof.SignedShift64Facts.SignedShift64Facts.native(Store.acc 76117%num(ActualRegisterLane.lane_store view))(Store.acc 76116%num(ActualRegisterLane.lane_store view))))in V7.
 rewrite NutProof.SignedShift64Facts.SignedShift64Facts.fit_native in V7.
 cbn[LoFirrtl.type_of_fexpr]in V8. rewrite T7 in V8.
 change(Store.acc 81034%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 81056%num(ActualRegisterLane.lane_store view)))in V8.
 rewrite V8 V7 dut_fit_uint_low;try reflexivity.
 all:repeat constructor.
Qed.

End DUTSRA64Leaf.
Module DUTSRA64Output.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp LoCircuit.LoCircuit.fit.
Ltac member := apply DUTSLL64Bindings.pending;cbn [DUTSLL64Bindings.statements List.In];tauto.
Ltac type64 := apply DUTSRA64LocalFacts.type64;cbn [DUTSLL64Bindings.targets64 List.In];tauto.
Lemma adder_type {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 TE.vtyp 81006%num(ActualFlatEdgeView.view_types view)=Fuint 65.
Proof.
 have[Frontier Equations]:=DUTSRA64LocalFacts.type_facts view.
 exact(checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes [::81006%num](Fuint 65)(ActualFlatEdgeView.view_types view)Frontier Equations Logic.eq_refl 81006%num(or_introl Logic.eq_refl)).
Qed.
Ltac type65:=first[apply adder_type|apply DUTSRA64LocalFacts.type65;cbn[DUTSLL64Bindings.targets65 List.In];tauto].
Lemma mux_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) sink control left right bit :
 List.In (@Snode VarOrder.T sink (@Emux VarOrder.T (@Eref VarOrder.T control) (@Eref VarOrder.T left) (@Eref VarOrder.T right))) DUTSLL64Bindings.statements ->
 TE.vtyp left (ActualFlatEdgeView.view_types view)=Fuint 64 -> TE.vtyp right (ActualFlatEdgeView.view_types view)=Fuint 65 ->
 Store.acc control (ActualRegisterLane.lane_store view)=[::bit] ->
 Store.acc sink (ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)
 (if bit then zext 1 (Store.acc left (ActualRegisterLane.lane_store view)) else Store.acc right (ActualRegisterLane.lane_store view)).
Proof.
 move=> Member Left Right Control.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ sink _ (ActualFlatEdgeView.view_nodes view sink _ (DUTSLL64Bindings.pending _ Member)) erefl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite Left Right Control in Value.
 destruct bit;cbn -[LoCircuit.LoCircuit.fit zext] in Value;rewrite ?zext0 in Value;exact Value.
Qed.
Lemma output_low {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (76393%num)(ActualRegisterLane.lane_store view)=low 64 (Store.acc (80783%num)(ActualRegisterLane.lane_store view)).
Proof.
 have [word [Value Sink]]:=ActualFlatEdgeView.view_connections view (76393%num)
 (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (80783%num))) ltac:(member).
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (80783%num))) choices phase [::]
 (LoFormalExpr.LoFormalExpr.ConnectionBody (76393%num))(ActualRegisterLane.lane_store view)(ActualFlatEdgeView.view_types view) erefl) in Value.
 have Equal:=Some_inj Value. subst word.
 change (Store.acc (76393%num)(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(TE.vtyp (76393%num)(ActualFlatEdgeView.view_types view))
 (extract 63 0(Store.acc (80783%num)(ActualRegisterLane.lane_store view)))) in Sink.
 have Typ:TE.vtyp (76393%num)(ActualFlatEdgeView.view_types view)=Fuint 64 by type64.
 rewrite Typ ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in Sink.
 have Extract:extract 63 0(Store.acc (80783%num)(ActualRegisterLane.lane_store view))=low 64(Store.acc (80783%num)(ActualRegisterLane.lane_store view)).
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
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76115%num(ActualRegisterLane.lane_store view)=from_nat 7 13 ->
 Store.acc 76393%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(ReferenceSRAActualArithmetic.calculate(Store.acc 76117%num(ActualRegisterLane.lane_store view))(Store.acc 76116%num(ActualRegisterLane.lane_store view))).
Proof.
 move=>Selected.
 have Leaf:=DUTSRA64Leaf.actual_leaf view Selected.
 have LeafFit:Store.acc 81034%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(ReferenceSRAActualArithmetic.calculate(Store.acc 76117%num(ActualRegisterLane.lane_store view))(Store.acc 76116%num(ActualRegisterLane.lane_store view))).
 { rewrite Leaf ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /ReferenceSRAActualArithmetic.calculate /SignedShift64Facts.SignedShift64Facts.calculate low_low;reflexivity. }
 have Control45832:=DUTSRA64LocalFacts.control_value view DUTSRA64LocalFacts.SraOp (81047%num) false Selected ltac:(cbn [DUTSRA64LocalFacts.control_fields List.In];tauto).
 have E45828:=mux_value view (81043%num) (81047%num) (81025%num) (81046%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45832.
 have Control45830:=DUTSRA64LocalFacts.control_value view DUTSRA64LocalFacts.SraOp (81045%num) (false) Selected ltac:(cbn [DUTSRA64LocalFacts.control_fields List.In];tauto).
 have E45825:=mux_value view (81040%num) (81045%num) (81044%num) (81043%num) (false)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45830.
 have Control45827:=DUTSRA64LocalFacts.control_value view DUTSRA64LocalFacts.SraOp (81042%num) false Selected ltac:(cbn [DUTSRA64LocalFacts.control_fields List.In];tauto).
 have E45822:=mux_value view (81037%num) (81042%num) (81041%num) (81040%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45827.
 have Control45824:=DUTSRA64LocalFacts.control_value view DUTSRA64LocalFacts.SraOp (81039%num) false Selected ltac:(cbn [DUTSRA64LocalFacts.control_fields List.In];tauto).
 have E45818:=mux_value view (81033%num) (81039%num) (81038%num) (81037%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45824.
 have Control45820:=DUTSRA64LocalFacts.control_value view DUTSRA64LocalFacts.SraOp (81035%num) (true) Selected ltac:(cbn [DUTSRA64LocalFacts.control_fields List.In];tauto).
 have E45811:=mux_value view (81026%num) (81035%num) (81034%num) (81033%num) (true)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45820.
 have Control45813:=DUTSRA64LocalFacts.control_value view DUTSRA64LocalFacts.SraOp (81028%num) (false) Selected ltac:(cbn [DUTSRA64LocalFacts.control_fields List.In];tauto).
 have E45741:=mux_value view (80956%num) (81028%num) (81027%num) (81026%num) (false)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45813.
 have Control45637:=DUTSRA64LocalFacts.control_value view DUTSRA64LocalFacts.SraOp (80852%num) (false) Selected ltac:(cbn [DUTSRA64LocalFacts.control_fields List.In];tauto).
 have E45568:=mux_value view (80783%num) (80852%num) (80957%num) (80956%num) (false)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45637.
 rewrite(output_low view)E45568 E45741 E45811 LeafFit.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent low_padded;reflexivity.
Qed.
End DUTSRA64Output.
Print Assumptions DUTSRA64Output.selected_output.
