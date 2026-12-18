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
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutUpdated Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutUpdated Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutUpdated Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutUpdated Require Import RFPortShiftRef RFPortDivider RFPortDivUnsigned. From NutProof Require Import MUL64Arithmetic Word32SignExtensionFacts.
From NutUpdated Require Import RFPortShiftDUT RFPortDivUnsignedWord RFPortAdd RFPortSub RFPortCompare RFPortPaired.
From NutProof Require SLLWArithmeticFacts SRLWArithmeticFacts SRAWArithmeticFacts.
Import RFSub.
From NutUpdated Require Import RFPortMulOperands.
Module ActualWordOperands.
Theorem dut_operand_41619_from_register choices phase previous inputs states
 (view:edge_view choices phase previous inputs states):
 Store.acc 76105%num (lane_store view) = C.fit (Fuint 64) (Store.acc 75901%num (lane_store view)).
Proof.
 apply lane_reference_connection.
 - apply MDUInputPortsBindings.pending. cbn[MDUInputPortsBindings.statements List.In];tauto.
 - apply DUTALUBitwise64WireTypes.field_type. cbn[DUTALUBitwise64WireTypes.typed_fields List.In];tauto.
Qed.
Theorem dut_operand_41618_from_register choices phase previous inputs states
 (view:edge_view choices phase previous inputs states):
 Store.acc 76104%num (lane_store view) = C.fit (Fuint 64) (Store.acc 75899%num (lane_store view)).
Proof.
 apply lane_reference_connection.
 - apply MDUInputPortsBindings.pending. cbn[MDUInputPortsBindings.statements List.In];tauto.
 - apply DUTALUBitwise64WireTypes.field_type. cbn[DUTALUBitwise64WireTypes.typed_fields List.In];tauto.
Qed.
End ActualWordOperands.
Import ActualWordOperands.
Module WordDUTNodes.
Definition nodes := [::lo_module_0_stmt_17446;lo_module_0_stmt_17447;lo_module_0_stmt_17448;lo_module_0_stmt_17449;lo_module_0_stmt_17450;lo_module_0_stmt_17451;lo_module_0_stmt_17452;lo_module_0_stmt_17453;lo_module_0_stmt_17463;lo_module_0_stmt_17464;lo_module_0_stmt_17503;lo_module_0_stmt_17504;lo_module_0_stmt_17505;lo_module_0_stmt_17506;lo_module_0_stmt_17507].
Definition positions:seq nat:=[::17446;17447;17448;17449;17450;17451;17452;17453;17463;17464;17503;17504;17505;17506;17507].
Lemma positions_exact:select positions=nodes.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:let k:=size lo_module_0_stmts in all(fun i=>i<k)positions.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Lemma equation {choices phase previous samples states}(view:edge_view choices phase previous samples states) j sink body :
 nth (@Sskip VarOrder.T) nodes j=@Snode VarOrder.T sink body -> j<size nodes ->
 N.final_node_equation choices phase [::] (view_types view) (lane_store view) sink body.
Proof.
 move=> Select Bound. apply (S.nodes (RFStorage.snapshot view)).
 rewrite -Select. have Member:=nth_list_member _ (@Sskip VarOrder.T) nodes j Bound.
 rewrite -positions_exact in Member.
 apply (selected_nth_member (@Sskip VarOrder.T) _ positions);last exact Member.
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
End WordDUTNodes.
Module DUTADDWLocalFacts.

Inductive operation := AddwOp.
Definition tag(op:operation):nat:=96.
Definition control_nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_17467;lo_module_0_stmt_17469;lo_module_0_stmt_17471;lo_module_0_stmt_17475;lo_module_0_stmt_17486;lo_module_0_stmt_17488;lo_module_0_stmt_17490;lo_module_0_stmt_17492;lo_module_0_stmt_17494;lo_module_0_stmt_17496;lo_module_0_stmt_17498;lo_module_0_stmt_17500;lo_module_0_stmt_17502;lo_module_0_stmt_17513].
Definition frontier op:=[::(76103%num,(Fuint 7,from_nat 7(tag op)))].
Definition control_fields(op:operation):seq(VarOrder.T*bool):=[::(81057%num,false);(81054%num,false);(81051%num,true);(81043%num,false);(81041%num,false);(81038%num,false);(81035%num,false);(81033%num,false);(81030%num,false);(81027%num,false);(81023%num,false);(81016%num,true);(80840%num,false)].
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
Local Opaque UpdatedNutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp firrtl.LoCircuit.LoCircuit.fit.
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
 Store.acc (76103%num)(ActualRegisterLane.lane_store view)=from_nat 7 (tag op) ->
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
End DUTADDWLocalFacts.
Module DUTADDWAdder.
Theorem adder_contract choices phase path te s left right :
  dut_add64_driver_equations choices phase path te s ->
  TE.vtyp (76103%num) te = Fuint 7 ->
  TE.vtyp (76105%num) te = Fuint 64 ->
  TE.vtyp (76104%num) te = Fuint 64 ->
  Store.acc (76103%num) s = from_nat 7 96 ->
  Store.acc (76105%num) s = left -> Store.acc (76104%num) s = right ->
  size left = 64%nat -> size right = 64%nat ->
  Store.acc (81066%num) s = [::false] /\
  Store.acc (80994%num) s = firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left right /\
  to_Zpos (low 64 (Store.acc (80994%num) s)) =
    ((to_Zpos left + to_Zpos right) mod 2 ^ 64)%Z.
Proof.
  move=> Equations FuncType LeftType RightType Selected LeftValue RightValue LeftSize RightSize.
  inversion Equations as [|head0 rest0 H0 Tail0]; subst head0 rest0.
  inversion Tail0 as [|head1 rest1 H1 Tail1]; subst head1 rest1.
  inversion Tail1 as [|head2 rest2 H2 Tail2]; subst head2 rest2.
  inversion Tail2 as [|head3 rest3 H3 Tail3]; subst head3 rest3.
  inversion Tail3 as [|head4 rest4 H4 Tail4]; subst head4 rest4.
  inversion Tail4 as [|head5 rest5 H5 Tail5]; subst head5 rest5.
  inversion Tail5 as [|head6 rest6 H6 Tail6]; subst head6 rest6.
  inversion Tail6 as [|head7 rest7 H7 Tail7]; subst head7 rest7.
  cbn [dut_add64_node_equation lo_module_0_stmt_17446] in H0.
  cbn [dut_add64_node_equation lo_module_0_stmt_17447] in H1.
  cbn [dut_add64_node_equation lo_module_0_stmt_17448] in H2.
  cbn [dut_add64_node_equation lo_module_0_stmt_17449] in H3.
  cbn [dut_add64_node_equation lo_module_0_stmt_17450] in H4.
  cbn [dut_add64_node_equation lo_module_0_stmt_17451] in H5.
  cbn [dut_add64_node_equation lo_module_0_stmt_17452] in H6.
  cbn [dut_add64_node_equation lo_module_0_stmt_17453] in H7.
  have [T0 V0] := dut_add64_node_legacy_value choices phase path te s _ _ H0 (Logic.eq_refl true).
  have [T1 V1] := dut_add64_node_legacy_value choices phase path te s _ _ H1 (Logic.eq_refl true).
  have [T2 V2] := dut_add64_node_legacy_value choices phase path te s _ _ H2 (Logic.eq_refl true).
  have [T3 V3] := dut_add64_node_legacy_value choices phase path te s _ _ H3 (Logic.eq_refl true).
  have [T4 V4] := dut_add64_node_legacy_value choices phase path te s _ _ H4 (Logic.eq_refl true).
  have [T5 V5] := dut_add64_node_legacy_value choices phase path te s _ _ H5 (Logic.eq_refl true).
  have [T6 V6] := dut_add64_node_legacy_value choices phase path te s _ _ H6 (Logic.eq_refl true).
  have [T7 V7] := dut_add64_node_legacy_value choices phase path te s _ _ H7 (Logic.eq_refl true).
  change (TE.vtyp (81071%num) te = Fuint 1) in T0.
  change (Store.acc (81071%num) s = DAC.fit (Fuint 1)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Uextr 6 6) (TE.vtyp (76103%num) te) (Store.acc (76103%num) s))) in V0.
  rewrite FuncType Selected in V0.
  change (Store.acc (81071%num) s = [::true]) in V0.
  change (TE.vtyp (81066%num) te = Fuint 1) in T1.
  change (Store.acc (81066%num) s = DAC.fit (Fuint 1)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (TE.vtyp (81071%num) te) (Fuint 1)
      (Store.acc (81071%num) s) [::false])) in V1.
  rewrite T0 V0 in V1.
  change (Store.acc (81066%num) s = [::false]) in V1.
  change (TE.vtyp (81070%num) te = Fuint 1) in T2.
  change (Store.acc (81070%num) s = DAC.fit (Fuint 1)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Uextr 0 0) (TE.vtyp (81066%num) te) (Store.acc (81066%num) s))) in V2.
  rewrite T1 V1 in V2.
  change (Store.acc (81070%num) s = [::false]) in V2.
  change (TE.vtyp (81069%num) te = Fuint 64) in T3.
  change (Store.acc (81069%num) s = DAC.fit (Fuint 64)
    (if ~~ is_zero (Store.acc (81070%num) s) then ones 64 else zeros 64)) in V3.
  rewrite V2 in V3.
  change (Store.acc (81069%num) s = zeros 64) in V3.
  change (TE.vtyp (81068%num) te = firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr
    (@Eprim_binop VarOrder.T Bxor (@Eref VarOrder.T (76104%num))
      (@Eref VarOrder.T (81069%num))) te) in T4.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T4. rewrite RightType T3 in T4.
  change (TE.vtyp (81068%num) te = Fuint 64) in T4.
  change (Store.acc (81068%num) s = DAC.fit
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_binop VarOrder.T Bxor
      (@Eref VarOrder.T (76104%num)) (@Eref VarOrder.T (81069%num))) te)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Bxor (TE.vtyp (76104%num) te) (TE.vtyp (81069%num) te)
      (Store.acc (76104%num) s) (Store.acc (81069%num) s))) in V4.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V4. rewrite RightType T3 RightValue V3 in V4.
  change (Store.acc (81068%num) s = DAC.fit (Fuint 64)
    (xorB (zext 0 right) (zext 0 (zeros 64)))) in V4.
  rewrite !zext0 in V4.
  have XorZero : xorB right (zeros 64) = right.
  { by rewrite -RightSize xorBC xor0B. }
  rewrite XorZero (dut_fit_at_width _ _ RightSize) in V4.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T5. rewrite LeftType T4 in T5.
  change (TE.vtyp (81067%num) te = Fuint 65) in T5.
  change (Store.acc (81067%num) s = DAC.fit
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_binop VarOrder.T Badd
      (@Eref VarOrder.T (76105%num)) (@Eref VarOrder.T (81068%num))) te)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Badd (TE.vtyp (76105%num) te) (TE.vtyp (81068%num) te)
      (Store.acc (76105%num) s) (Store.acc (81068%num) s))) in V5.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V5. rewrite LeftType T4 LeftValue V4 in V5.
  change (Store.acc (81067%num) s = DAC.fit (Fuint 65) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left right)) in V5.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T6. rewrite T5 T1 in T6.
  change (TE.vtyp (81065%num) te = Fuint 66) in T6.
  change (Store.acc (81065%num) s = DAC.fit
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_binop VarOrder.T Badd
      (@Eref VarOrder.T (81067%num)) (@Eref VarOrder.T (81066%num))) te)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Badd (TE.vtyp (81067%num) te) (TE.vtyp (81066%num) te)
      (Store.acc (81067%num) s) (Store.acc (81066%num) s))) in V6.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V6. rewrite T5 T1 V5 V1 in V6.
  change (Store.acc (81065%num) s = DAC.fit (Fuint 66)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext (DAC.fit (Fuint 65) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left right)) [::false])) in V6.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T7. rewrite T6 in T7.
  change (TE.vtyp (80994%num) te = Fuint 65) in T7.
  change (Store.acc (80994%num) s = DAC.fit
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (81065%num))) te)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Utail 1) (TE.vtyp (81065%num) te) (Store.acc (81065%num) s))) in V7.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V7. rewrite T6 V6 in V7.
  change (Store.acc (80994%num) s = dut_add64_extended_path left right) in V7.
  rewrite (dut_add64_extended_path_correct _ _ LeftSize RightSize) in V7.
  split; [exact V1|]. split; [exact V7|].
  rewrite V7. exact (dut_add64_modular_value left right).
Qed.
Theorem actual_adder {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76103%num(ActualRegisterLane.lane_store view)=from_nat 7 96 ->
 Store.acc 80994%num(ActualRegisterLane.lane_store view)=LoFirrtl.addB_ext
 (Store.acc 76105%num(ActualRegisterLane.lane_store view))
 (Store.acc 76104%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Selected.
 have Equations:dut_add64_driver_equations choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view).
 { unfold dut_add64_driver_equations,dut_add64_cone_stmts.
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 0 81071%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 1 81066%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 2 81070%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 3 81069%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 4 81068%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 5 81067%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 6 81065%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 7 80994%num _ Logic.eq_refl Logic.eq_refl).
   constructor. }
 have FT:=DUTALUBitwise64WireTypes.field_type view 76103%num(Fuint 7)ltac:(cbn[DUTALUBitwise64WireTypes.typed_fields List.In];tauto).
 have LT:=DUTALUBitwise64WireTypes.field_type view 76105%num(Fuint 64)ltac:(cbn[DUTALUBitwise64WireTypes.typed_fields List.In];tauto).
 have RT:=DUTALUBitwise64WireTypes.field_type view 76104%num(Fuint 64)ltac:(cbn[DUTALUBitwise64WireTypes.typed_fields List.In];tauto).
 have LW:size(Store.acc 76105%num(ActualRegisterLane.lane_store view))=64 by rewrite(dut_operand_41619_from_register choices phase previous inputs states view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have RW:size(Store.acc 76104%num(ActualRegisterLane.lane_store view))=64 by rewrite(dut_operand_41618_from_register choices phase previous inputs states view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[_[Adder _]]:=adder_contract choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)_ _ Equations FT LT RT Selected Logic.eq_refl Logic.eq_refl LW RW.
 exact Adder.
Qed.
End DUTADDWAdder.
Module DUTADDWOutput.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp LoCircuit.LoCircuit.fit.
Ltac member := apply DUTSLL64Bindings.pending;cbn [DUTSLL64Bindings.statements List.In];tauto.
Ltac type64 := apply DUTADDWLocalFacts.type64;cbn [DUTSLL64Bindings.targets64 List.In];tauto.
Lemma adder_type {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 TE.vtyp 80994%num(ActualFlatEdgeView.view_types view)=Fuint 65.
Proof.
 have[Frontier Equations]:=DUTADDWLocalFacts.type_facts view.
 exact(checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes [::80994%num](Fuint 65)(ActualFlatEdgeView.view_types view)Frontier Equations Logic.eq_refl 80994%num(or_introl Logic.eq_refl)).
Qed.
Ltac type65:=first[apply adder_type|apply DUTADDWLocalFacts.type65;cbn[DUTSLL64Bindings.targets65 List.In];tauto].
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
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76103%num(ActualRegisterLane.lane_store view)=from_nat 7 96 ->
 Store.acc 76381%num(ActualRegisterLane.lane_store view)=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(LoFirrtl.addB_ext(Store.acc 76105%num(ActualRegisterLane.lane_store view))(Store.acc 76104%num(ActualRegisterLane.lane_store view))).
Proof.
 move=>Selected.
 have Adder:=DUTADDWAdder.actual_adder view Selected.
 have Control45840:=DUTADDWLocalFacts.control_value view DUTADDWLocalFacts.AddwOp 81043%num false Selected ltac:(cbn[DUTADDWLocalFacts.control_fields List.In];tauto).
 have E45836:=mux_value view 81039%num 81043%num 81042%num 80994%num false ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45840.
 have Control45838:=DUTADDWLocalFacts.control_value view DUTADDWLocalFacts.AddwOp 81041%num false Selected ltac:(cbn[DUTADDWLocalFacts.control_fields List.In];tauto).
 have E45833:=mux_value view 81036%num 81041%num 81040%num 81039%num false ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45838.
 have Control45835:=DUTADDWLocalFacts.control_value view DUTADDWLocalFacts.AddwOp 81038%num false Selected ltac:(cbn[DUTADDWLocalFacts.control_fields List.In];tauto).
 have E45831:=mux_value view 81034%num 81038%num 81037%num 81036%num false ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45835.
 have Control45832:=DUTADDWLocalFacts.control_value view DUTADDWLocalFacts.AddwOp (81035%num) false Selected ltac:(cbn [DUTADDWLocalFacts.control_fields List.In];tauto).
 have E45828:=mux_value view (81031%num) (81035%num) (81013%num) (81034%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45832.
 have Control45830:=DUTADDWLocalFacts.control_value view DUTADDWLocalFacts.AddwOp (81033%num) (false) Selected ltac:(cbn [DUTADDWLocalFacts.control_fields List.In];tauto).
 have E45825:=mux_value view (81028%num) (81033%num) (81032%num) (81031%num) (false)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45830.
 have Control45827:=DUTADDWLocalFacts.control_value view DUTADDWLocalFacts.AddwOp (81030%num) false Selected ltac:(cbn [DUTADDWLocalFacts.control_fields List.In];tauto).
 have E45822:=mux_value view (81025%num) (81030%num) (81029%num) (81028%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45827.
 have Control45824:=DUTADDWLocalFacts.control_value view DUTADDWLocalFacts.AddwOp (81027%num) false Selected ltac:(cbn [DUTADDWLocalFacts.control_fields List.In];tauto).
 have E45818:=mux_value view (81021%num) (81027%num) (81026%num) (81025%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45824.
 have Control45820:=DUTADDWLocalFacts.control_value view DUTADDWLocalFacts.AddwOp (81023%num) (false) Selected ltac:(cbn [DUTADDWLocalFacts.control_fields List.In];tauto).
 have E45811:=mux_value view (81014%num) (81023%num) (81022%num) (81021%num) (false)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45820.
 have Control45813:=DUTADDWLocalFacts.control_value view DUTADDWLocalFacts.AddwOp (81016%num) (true) Selected ltac:(cbn [DUTADDWLocalFacts.control_fields List.In];tauto).
 have E45741:=mux_value view (80944%num) (81016%num) (81015%num) (81014%num) (true)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45813.
 have Control45637:=DUTADDWLocalFacts.control_value view DUTADDWLocalFacts.AddwOp (80840%num) (false) Selected ltac:(cbn [DUTADDWLocalFacts.control_fields List.In];tauto).
 have E45568:=mux_value view (80771%num) (80840%num) (80945%num) (80944%num) (false)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45637.
 have EqLow:=WordDUTNodes.equation view 10 81017%num _ Logic.eq_refl Logic.eq_refl.
 have[LowType LowValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EqLow Logic.eq_refl.
 have InputType:TE.vtyp 81014%num(ActualFlatEdgeView.view_types view)=Fuint 65 by type65.
 cbn[LoFirrtl.type_of_fexpr]in LowType.
 change(Store.acc 81017%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 81014%num(ActualRegisterLane.lane_store view))))in LowValue.
 have LowWidth:size(Store.acc 81017%num(ActualRegisterLane.lane_store view))=32 by rewrite LowValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[_ Word]:=Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)81017%num 81020%num 81019%num 81018%num 81015%num LowType LowWidth
 (WordDUTNodes.equation view 11 81020%num _ Logic.eq_refl Logic.eq_refl)
 (WordDUTNodes.equation view 12 81019%num _ Logic.eq_refl Logic.eq_refl)
 (WordDUTNodes.equation view 13 81018%num _ Logic.eq_refl Logic.eq_refl)
 (WordDUTNodes.equation view 14 81015%num _ Logic.eq_refl Logic.eq_refl).
 have Extract:forall word,extract 31 0 word=low 32 word.
 { move=>word. symmetry. exact(@low_as_extract 32 word Logic.eq_refl). }
 rewrite LowValue E45811 E45818 E45822 E45825 E45828 E45831 E45833 E45836 Adder Extract
 /Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 !(low_low _ (Logic.eq_refl true:32<=65))!(low_low _ (leqnn 32))in Word.
 have WordFit:Store.acc 81015%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(LoFirrtl.addB_ext(Store.acc 76105%num(ActualRegisterLane.lane_store view))(Store.acc 76104%num(ActualRegisterLane.lane_store view)))).
 { rewrite Word. symmetry. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. apply Word32SignExtensionFacts.Word32SignExtensionFacts.width. }
 rewrite(output_low view)E45568 E45741 WordFit !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent low_padded.
 apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. apply Word32SignExtensionFacts.Word32SignExtensionFacts.width.
Qed.
End DUTADDWOutput.
Print Assumptions DUTADDWOutput.selected_output.
Module DUTSUBWLocalFacts.

Inductive operation := SubwOp.
Definition tag(op:operation):nat:=40.
Definition control_nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_17467;lo_module_0_stmt_17469;lo_module_0_stmt_17471;lo_module_0_stmt_17475;lo_module_0_stmt_17486;lo_module_0_stmt_17488;lo_module_0_stmt_17490;lo_module_0_stmt_17492;lo_module_0_stmt_17494;lo_module_0_stmt_17496;lo_module_0_stmt_17498;lo_module_0_stmt_17500;lo_module_0_stmt_17502;lo_module_0_stmt_17513].
Definition frontier op:=[::(76103%num,(Fuint 7,from_nat 7(tag op)))].
Definition control_fields(op:operation):seq(VarOrder.T*bool):=[::(81057%num,false);(81054%num,false);(81051%num,true);(81043%num,false);(81041%num,false);(81038%num,false);(81035%num,false);(81033%num,false);(81030%num,false);(81027%num,false);(81023%num,false);(81016%num,true);(80840%num,false)].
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
Local Opaque UpdatedNutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp firrtl.LoCircuit.LoCircuit.fit.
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
 Store.acc (76103%num)(ActualRegisterLane.lane_store view)=from_nat 7 (tag op) ->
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
End DUTSUBWLocalFacts.
Module DUTSUBWAdder.
Theorem actual_adder {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76103%num(ActualRegisterLane.lane_store view)=from_nat 7 40 ->
 Store.acc 80994%num(ActualRegisterLane.lane_store view)=dut_sub64_result65
 (Store.acc 76105%num(ActualRegisterLane.lane_store view))
 (Store.acc 76104%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Selected.
 have Equations:dut_add64_driver_equations choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view).
 { unfold dut_add64_driver_equations,dut_add64_cone_stmts.
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 0 81071%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 1 81066%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 2 81070%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 3 81069%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 4 81068%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 5 81067%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 6 81065%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(WordDUTNodes.equation view 7 80994%num _ Logic.eq_refl Logic.eq_refl).
   constructor. }
 have FT:=DUTALUBitwise64WireTypes.field_type view 76103%num(Fuint 7)ltac:(cbn[DUTALUBitwise64WireTypes.typed_fields List.In];tauto).
 have LT:=DUTALUBitwise64WireTypes.field_type view 76105%num(Fuint 64)ltac:(cbn[DUTALUBitwise64WireTypes.typed_fields List.In];tauto).
 have RT:=DUTALUBitwise64WireTypes.field_type view 76104%num(Fuint 64)ltac:(cbn[DUTALUBitwise64WireTypes.typed_fields List.In];tauto).
 have LW:size(Store.acc 76105%num(ActualRegisterLane.lane_store view))=64 by rewrite(dut_operand_41619_from_register choices phase previous inputs states view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have RW:size(Store.acc 76104%num(ActualRegisterLane.lane_store view))=64 by rewrite(dut_operand_41618_from_register choices phase previous inputs states view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[_[Adder _]]:=DUTSubtractAdder.actual_subtract_adder_contract choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)_ _(from_nat 7 40)Equations FT LT RT Selected Logic.eq_refl Logic.eq_refl Logic.eq_refl LW RW.
 exact Adder.
Qed.
End DUTSUBWAdder.
Module DUTSUBWOutput.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp LoCircuit.LoCircuit.fit.
Ltac member := apply DUTSLL64Bindings.pending;cbn [DUTSLL64Bindings.statements List.In];tauto.
Ltac type64 := apply DUTSUBWLocalFacts.type64;cbn [DUTSLL64Bindings.targets64 List.In];tauto.
Lemma adder_type {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 TE.vtyp 80994%num(ActualFlatEdgeView.view_types view)=Fuint 65.
Proof.
 have[Frontier Equations]:=DUTSUBWLocalFacts.type_facts view.
 exact(checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes [::80994%num](Fuint 65)(ActualFlatEdgeView.view_types view)Frontier Equations Logic.eq_refl 80994%num(or_introl Logic.eq_refl)).
Qed.
Ltac type65:=first[apply adder_type|apply DUTSUBWLocalFacts.type65;cbn[DUTSLL64Bindings.targets65 List.In];tauto].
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
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76103%num(ActualRegisterLane.lane_store view)=from_nat 7 40 ->
 Store.acc 76381%num(ActualRegisterLane.lane_store view)=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(dut_sub64_result65(Store.acc 76105%num(ActualRegisterLane.lane_store view))(Store.acc 76104%num(ActualRegisterLane.lane_store view))).
Proof.
 move=>Selected.
 have Adder:=DUTSUBWAdder.actual_adder view Selected.
 have Control45840:=DUTSUBWLocalFacts.control_value view DUTSUBWLocalFacts.SubwOp 81043%num false Selected ltac:(cbn[DUTSUBWLocalFacts.control_fields List.In];tauto).
 have E45836:=mux_value view 81039%num 81043%num 81042%num 80994%num false ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45840.
 have Control45838:=DUTSUBWLocalFacts.control_value view DUTSUBWLocalFacts.SubwOp 81041%num false Selected ltac:(cbn[DUTSUBWLocalFacts.control_fields List.In];tauto).
 have E45833:=mux_value view 81036%num 81041%num 81040%num 81039%num false ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45838.
 have Control45835:=DUTSUBWLocalFacts.control_value view DUTSUBWLocalFacts.SubwOp 81038%num false Selected ltac:(cbn[DUTSUBWLocalFacts.control_fields List.In];tauto).
 have E45831:=mux_value view 81034%num 81038%num 81037%num 81036%num false ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45835.
 have Control45832:=DUTSUBWLocalFacts.control_value view DUTSUBWLocalFacts.SubwOp (81035%num) false Selected ltac:(cbn [DUTSUBWLocalFacts.control_fields List.In];tauto).
 have E45828:=mux_value view (81031%num) (81035%num) (81013%num) (81034%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45832.
 have Control45830:=DUTSUBWLocalFacts.control_value view DUTSUBWLocalFacts.SubwOp (81033%num) (false) Selected ltac:(cbn [DUTSUBWLocalFacts.control_fields List.In];tauto).
 have E45825:=mux_value view (81028%num) (81033%num) (81032%num) (81031%num) (false)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45830.
 have Control45827:=DUTSUBWLocalFacts.control_value view DUTSUBWLocalFacts.SubwOp (81030%num) false Selected ltac:(cbn [DUTSUBWLocalFacts.control_fields List.In];tauto).
 have E45822:=mux_value view (81025%num) (81030%num) (81029%num) (81028%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45827.
 have Control45824:=DUTSUBWLocalFacts.control_value view DUTSUBWLocalFacts.SubwOp (81027%num) false Selected ltac:(cbn [DUTSUBWLocalFacts.control_fields List.In];tauto).
 have E45818:=mux_value view (81021%num) (81027%num) (81026%num) (81025%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45824.
 have Control45820:=DUTSUBWLocalFacts.control_value view DUTSUBWLocalFacts.SubwOp (81023%num) (false) Selected ltac:(cbn [DUTSUBWLocalFacts.control_fields List.In];tauto).
 have E45811:=mux_value view (81014%num) (81023%num) (81022%num) (81021%num) (false)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45820.
 have Control45813:=DUTSUBWLocalFacts.control_value view DUTSUBWLocalFacts.SubwOp (81016%num) (true) Selected ltac:(cbn [DUTSUBWLocalFacts.control_fields List.In];tauto).
 have E45741:=mux_value view (80944%num) (81016%num) (81015%num) (81014%num) (true)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45813.
 have Control45637:=DUTSUBWLocalFacts.control_value view DUTSUBWLocalFacts.SubwOp (80840%num) (false) Selected ltac:(cbn [DUTSUBWLocalFacts.control_fields List.In];tauto).
 have E45568:=mux_value view (80771%num) (80840%num) (80945%num) (80944%num) (false)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45637.
 have EqLow:=WordDUTNodes.equation view 10 81017%num _ Logic.eq_refl Logic.eq_refl.
 have[LowType LowValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EqLow Logic.eq_refl.
 have InputType:TE.vtyp 81014%num(ActualFlatEdgeView.view_types view)=Fuint 65 by type65.
 cbn[LoFirrtl.type_of_fexpr]in LowType.
 change(Store.acc 81017%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 81014%num(ActualRegisterLane.lane_store view))))in LowValue.
 have LowWidth:size(Store.acc 81017%num(ActualRegisterLane.lane_store view))=32 by rewrite LowValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[_ Word]:=Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)81017%num 81020%num 81019%num 81018%num 81015%num LowType LowWidth
 (WordDUTNodes.equation view 11 81020%num _ Logic.eq_refl Logic.eq_refl)
 (WordDUTNodes.equation view 12 81019%num _ Logic.eq_refl Logic.eq_refl)
 (WordDUTNodes.equation view 13 81018%num _ Logic.eq_refl Logic.eq_refl)
 (WordDUTNodes.equation view 14 81015%num _ Logic.eq_refl Logic.eq_refl).
 have Extract:forall word,extract 31 0 word=low 32 word.
 { move=>word. symmetry. exact(@low_as_extract 32 word Logic.eq_refl). }
 rewrite LowValue E45811 E45818 E45822 E45825 E45828 E45831 E45833 E45836 Adder Extract
 /Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 !(low_low _ (Logic.eq_refl true:32<=65))!(low_low _ (leqnn 32))in Word.
 have WordFit:Store.acc 81015%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(dut_sub64_result65(Store.acc 76105%num(ActualRegisterLane.lane_store view))(Store.acc 76104%num(ActualRegisterLane.lane_store view)))).
 { rewrite Word. symmetry. rewrite /Word32SignExtensionFacts.Word32SignExtensionFacts.calculate /dut_sub64_result65 (low_low _ (Logic.eq_refl true:32<=65)). apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_sext size_low. }
 rewrite(output_low view)E45568 E45741 WordFit !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent low_padded.
 apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. apply Word32SignExtensionFacts.Word32SignExtensionFacts.width.
Qed.
End DUTSUBWOutput.
Print Assumptions DUTSUBWOutput.selected_output.
Module DUTSLLWLocalFacts.

Inductive operation := SllwOp.
Definition tag(op:operation):nat:=33.
Definition control_nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_17467;lo_module_0_stmt_17469;lo_module_0_stmt_17471;lo_module_0_stmt_17475;lo_module_0_stmt_17486;lo_module_0_stmt_17488;lo_module_0_stmt_17490;lo_module_0_stmt_17492;lo_module_0_stmt_17494;lo_module_0_stmt_17496;lo_module_0_stmt_17498;lo_module_0_stmt_17500;lo_module_0_stmt_17502;lo_module_0_stmt_17513].
Definition frontier op:=[::(76103%num,(Fuint 7,from_nat 7(tag op)))].
Definition control_fields(op:operation):seq(VarOrder.T*bool):=[::(81057%num,false);(81054%num,false);(81051%num,true);(81043%num,true);(81041%num,false);(81038%num,false);(81035%num,false);(81033%num,false);(81030%num,false);(81027%num,false);(81023%num,false);(81016%num,true);(80840%num,false)].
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
Local Opaque UpdatedNutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp firrtl.LoCircuit.LoCircuit.fit.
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
 Store.acc (76103%num)(ActualRegisterLane.lane_store view)=from_nat 7 (tag op) ->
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
End DUTSLLWLocalFacts.
Module DUTSLLWLeaf.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTSLL64Bindings.pending;cbn[DUTSLL64Bindings.statements List.In];tauto.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) id expr:
 List.In(@Snode VarOrder.T id expr)DUTSLL64Bindings.statements ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)(@Snode VarOrder.T id expr).
Proof. move=>M. exact(ActualFlatEdgeView.view_nodes view _ _(DUTSLL64Bindings.pending _ M)). Qed.
Lemma type_extra {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) id:
 List.In id [::81056%num;81053%num] ->TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. have[Frontier Equations]:=DUTSLLWLocalFacts.type_facts view.
 exact(checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes [::81056%num;81053%num](Fuint 64)(ActualFlatEdgeView.view_types view)Frontier Equations Logic.eq_refl id Member).
Qed.
Theorem actual_leaf {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76103%num(ActualRegisterLane.lane_store view)=from_nat 7 33 ->
 Store.acc 81042%num(ActualRegisterLane.lane_store view)=SLLWArithmeticFacts.SLLWArithmeticFacts.unword(Store.acc 76105%num(ActualRegisterLane.lane_store view))(Store.acc 76104%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Selected.
 have C54:=DUTSLLWLocalFacts.control_value view DUTSLLWLocalFacts.SllwOp 81057%num false Selected ltac:(cbn[DUTSLLWLocalFacts.control_fields List.In];tauto).
 have C51:=DUTSLLWLocalFacts.control_value view DUTSLLWLocalFacts.SllwOp 81054%num false Selected ltac:(cbn[DUTSLLWLocalFacts.control_fields List.In];tauto).
 have C48:=DUTSLLWLocalFacts.control_value view DUTSLLWLocalFacts.SllwOp 81051%num true Selected ltac:(cbn[DUTSLLWLocalFacts.control_fields List.In];tauto).
 have LT:=DUTSLLWLocalFacts.type64 view 76105%num ltac:(cbn[DUTSLL64Bindings.targets64 List.In];tauto).
 have RT:=DUTSLLWLocalFacts.type64 view 76104%num ltac:(cbn[DUTSLL64Bindings.targets64 List.In];tauto).
 have E0:=equation view 81055%num (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (76105%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E1:=equation view 81052%num (@Emux VarOrder.T (@Eref VarOrder.T (81057%num)) (@Eref VarOrder.T (81056%num)) (@Eref VarOrder.T (81055%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E2:=equation view 81047%num (@Emux VarOrder.T (@Eref VarOrder.T (81054%num)) (@Eref VarOrder.T (81053%num)) (@Eref VarOrder.T (81052%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E3:=equation view 81050%num (@Eprim_unop VarOrder.T (Uextr 4 0) (@Eref VarOrder.T (76104%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E4:=equation view 81049%num (@Eprim_unop VarOrder.T (Uextr 5 0) (@Eref VarOrder.T (76104%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E5:=equation view 81045%num (@Emux VarOrder.T (@Eref VarOrder.T (81051%num)) (@Eref VarOrder.T (81050%num)) (@Eref VarOrder.T (81049%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E6:=equation view 81048%num (@Eprim_binop VarOrder.T Bdshl (@Eref VarOrder.T (81047%num)) (@Eref VarOrder.T (81045%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E7:=equation view 81042%num (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (81048%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T5 V5]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E5 Logic.eq_refl.
 have[T6 V6]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E6 Logic.eq_refl.
 have[T7 V7]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E7 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite ?LT in T0,V0.
 change(Store.acc 81055%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 76105%num(ActualRegisterLane.lane_store view))))in V0.
 have Extract:forall n word,extract n 0 word=low n.+1 word by move=>n word;rewrite -(@low_as_extract n.+1 word Logic.eq_refl).
 rewrite Extract dut_fit_uint_low low_low in V0;last reflexivity.
 have T53:=type_extra view 81056%num ltac:(cbn[List.In];tauto).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V1. cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite T53 T0 in T1,V1.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C54 in V1. cbn -[LoCircuit.LoCircuit.fit zext]in V1. rewrite zext0 V0 dut_fit_uint_low low_low in V1;last reflexivity.
 have T50:=type_extra view 81053%num ltac:(cbn[List.In];tauto).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V2. cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite T50 T1 in T2,V2.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C51 in V2. cbn -[LoCircuit.LoCircuit.fit zext]in V2. rewrite zext0 V1 dut_fit_uint_low low_low in V2;last reflexivity.
 cbn[LoFirrtl.type_of_fexpr]in T3,V3,T4,V4. rewrite ?RT in T3,V3,T4,V4.
 change(Store.acc 81049%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(extract 5 0(Store.acc 76104%num(ActualRegisterLane.lane_store view))))in V4.
 rewrite Extract dut_fit_uint_low low_low in V4;last reflexivity.
 change(Store.acc 81050%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(extract 4 0(Store.acc 76104%num(ActualRegisterLane.lane_store view))))in V3.
 rewrite Extract dut_fit_uint_low low_low in V3;last reflexivity.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V5. cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite T3 T4 in T5,V5.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C48 in V5. cbn -[LoCircuit.LoCircuit.fit zext]in V5. rewrite ?zext0 V3 in V5.
 have ZWidth:size(zext 1(low 5(Store.acc 76104%num(ActualRegisterLane.lane_store view))))=6 by rewrite size_zext size_low.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 6 _ ZWidth)in V5.
 rewrite LoExpressionFacts.value_binary in V6. cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite T2 T5 in T6,V6.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V2 V5 in V6.
 cbn[LoFirrtl.type_of_fexpr]in V7. rewrite ?T6 in V7.
 change(Store.acc 81042%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 81048%num(ActualRegisterLane.lane_store view))))in V7.
 rewrite V7 Extract V6 !dut_fit_uint_low !low_low;try reflexivity.
 all: repeat constructor.
Qed.
End DUTSLLWLeaf.
Module DUTSLLWOutput.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp LoCircuit.LoCircuit.fit.
Ltac member := apply DUTSLL64Bindings.pending;cbn [DUTSLL64Bindings.statements List.In];tauto.
Ltac type64 := apply DUTSLLWLocalFacts.type64;cbn [DUTSLL64Bindings.targets64 List.In];tauto.
Lemma adder_type {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 TE.vtyp 80994%num(ActualFlatEdgeView.view_types view)=Fuint 65.
Proof.
 have[Frontier Equations]:=DUTSLLWLocalFacts.type_facts view.
 exact(checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes [::80994%num](Fuint 65)(ActualFlatEdgeView.view_types view)Frontier Equations Logic.eq_refl 80994%num(or_introl Logic.eq_refl)).
Qed.
Ltac type65:=first[apply adder_type|apply DUTSLLWLocalFacts.type65;cbn[DUTSLL64Bindings.targets65 List.In];tauto].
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
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76103%num(ActualRegisterLane.lane_store view)=from_nat 7 33 ->
 Store.acc 76381%num(ActualRegisterLane.lane_store view)=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(SLLWArithmeticFacts.SLLWArithmeticFacts.unword(Store.acc 76105%num(ActualRegisterLane.lane_store view))(Store.acc 76104%num(ActualRegisterLane.lane_store view))).
Proof.
 move=>Selected.
 have Leaf:=DUTSLLWLeaf.actual_leaf view Selected.
 have Control45840:=DUTSLLWLocalFacts.control_value view DUTSLLWLocalFacts.SllwOp 81043%num true Selected ltac:(cbn[DUTSLLWLocalFacts.control_fields List.In];tauto).
 have E45836:=mux_value view 81039%num 81043%num 81042%num 80994%num true ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45840.
 have Control45838:=DUTSLLWLocalFacts.control_value view DUTSLLWLocalFacts.SllwOp 81041%num false Selected ltac:(cbn[DUTSLLWLocalFacts.control_fields List.In];tauto).
 have E45833:=mux_value view 81036%num 81041%num 81040%num 81039%num false ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45838.
 have Control45835:=DUTSLLWLocalFacts.control_value view DUTSLLWLocalFacts.SllwOp 81038%num false Selected ltac:(cbn[DUTSLLWLocalFacts.control_fields List.In];tauto).
 have E45831:=mux_value view 81034%num 81038%num 81037%num 81036%num false ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45835.
 have Control45832:=DUTSLLWLocalFacts.control_value view DUTSLLWLocalFacts.SllwOp (81035%num) false Selected ltac:(cbn [DUTSLLWLocalFacts.control_fields List.In];tauto).
 have E45828:=mux_value view (81031%num) (81035%num) (81013%num) (81034%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45832.
 have Control45830:=DUTSLLWLocalFacts.control_value view DUTSLLWLocalFacts.SllwOp (81033%num) (false) Selected ltac:(cbn [DUTSLLWLocalFacts.control_fields List.In];tauto).
 have E45825:=mux_value view (81028%num) (81033%num) (81032%num) (81031%num) (false)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45830.
 have Control45827:=DUTSLLWLocalFacts.control_value view DUTSLLWLocalFacts.SllwOp (81030%num) false Selected ltac:(cbn [DUTSLLWLocalFacts.control_fields List.In];tauto).
 have E45822:=mux_value view (81025%num) (81030%num) (81029%num) (81028%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45827.
 have Control45824:=DUTSLLWLocalFacts.control_value view DUTSLLWLocalFacts.SllwOp (81027%num) false Selected ltac:(cbn [DUTSLLWLocalFacts.control_fields List.In];tauto).
 have E45818:=mux_value view (81021%num) (81027%num) (81026%num) (81025%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45824.
 have Control45820:=DUTSLLWLocalFacts.control_value view DUTSLLWLocalFacts.SllwOp (81023%num) (false) Selected ltac:(cbn [DUTSLLWLocalFacts.control_fields List.In];tauto).
 have E45811:=mux_value view (81014%num) (81023%num) (81022%num) (81021%num) (false)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45820.
 have Control45813:=DUTSLLWLocalFacts.control_value view DUTSLLWLocalFacts.SllwOp (81016%num) (true) Selected ltac:(cbn [DUTSLLWLocalFacts.control_fields List.In];tauto).
 have E45741:=mux_value view (80944%num) (81016%num) (81015%num) (81014%num) (true)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45813.
 have Control45637:=DUTSLLWLocalFacts.control_value view DUTSLLWLocalFacts.SllwOp (80840%num) (false) Selected ltac:(cbn [DUTSLLWLocalFacts.control_fields List.In];tauto).
 have E45568:=mux_value view (80771%num) (80840%num) (80945%num) (80944%num) (false)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45637.
 have EqLow:=WordDUTNodes.equation view 10 81017%num _ Logic.eq_refl Logic.eq_refl.
 have[LowType LowValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EqLow Logic.eq_refl.
 have InputType:TE.vtyp 81014%num(ActualFlatEdgeView.view_types view)=Fuint 65 by type65.
 cbn[LoFirrtl.type_of_fexpr]in LowType.
 change(Store.acc 81017%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 81014%num(ActualRegisterLane.lane_store view))))in LowValue.
 have LowWidth:size(Store.acc 81017%num(ActualRegisterLane.lane_store view))=32 by rewrite LowValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[_ Word]:=Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)81017%num 81020%num 81019%num 81018%num 81015%num LowType LowWidth
 (WordDUTNodes.equation view 11 81020%num _ Logic.eq_refl Logic.eq_refl)
 (WordDUTNodes.equation view 12 81019%num _ Logic.eq_refl Logic.eq_refl)
 (WordDUTNodes.equation view 13 81018%num _ Logic.eq_refl Logic.eq_refl)
 (WordDUTNodes.equation view 14 81015%num _ Logic.eq_refl Logic.eq_refl).
 have Extract:forall word,extract 31 0 word=low 32 word.
 { move=>word. symmetry. exact(@low_as_extract 32 word Logic.eq_refl). }
 rewrite LowValue E45811 E45818 E45822 E45825 E45828 E45831 E45833 E45836 Leaf Extract
 /Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 !(low_low _ (Logic.eq_refl true:32<=65))!(low_low _ (leqnn 32))in Word.
 have LeafWidth:size(SLLWArithmeticFacts.SLLWArithmeticFacts.unword(Store.acc 76105%num(ActualRegisterLane.lane_store view))(Store.acc 76104%num(ActualRegisterLane.lane_store view)))=64 by rewrite /SLLWArithmeticFacts.SLLWArithmeticFacts.unword size_low.
 rewrite(SLLWArithmeticFacts.SLLWArithmeticFacts.low_zext_le 32 1 (SLLWArithmeticFacts.SLLWArithmeticFacts.unword(Store.acc 76105%num(ActualRegisterLane.lane_store view))(Store.acc 76104%num(ActualRegisterLane.lane_store view))) ltac:(rewrite LeafWidth;reflexivity))in Word.
 have WordFit:Store.acc 81015%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(SLLWArithmeticFacts.SLLWArithmeticFacts.unword(Store.acc 76105%num(ActualRegisterLane.lane_store view))(Store.acc 76104%num(ActualRegisterLane.lane_store view)))).
 { rewrite Word. symmetry. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. apply Word32SignExtensionFacts.Word32SignExtensionFacts.width. }
 rewrite(output_low view)E45568 E45741 WordFit !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent low_padded.
 apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. apply Word32SignExtensionFacts.Word32SignExtensionFacts.width.
Qed.
End DUTSLLWOutput.
Print Assumptions DUTSLLWOutput.selected_output.
Module DUTSRLWLocalFacts.

Inductive operation := SrlwOp.
Definition tag(op:operation):nat:=37.
Definition control_nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_17467;lo_module_0_stmt_17469;lo_module_0_stmt_17471;lo_module_0_stmt_17475;lo_module_0_stmt_17486;lo_module_0_stmt_17488;lo_module_0_stmt_17490;lo_module_0_stmt_17492;lo_module_0_stmt_17494;lo_module_0_stmt_17496;lo_module_0_stmt_17498;lo_module_0_stmt_17500;lo_module_0_stmt_17502;lo_module_0_stmt_17513].
Definition frontier op:=[::(76103%num,(Fuint 7,from_nat 7(tag op)))].
Definition control_fields(op:operation):seq(VarOrder.T*bool):=[::(81057%num,true);(81054%num,false);(81051%num,true);(81043%num,false);(81041%num,false);(81038%num,false);(81035%num,false);(81033%num,true);(81030%num,false);(81027%num,false);(81023%num,false);(81016%num,true);(80840%num,false)].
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
Local Opaque UpdatedNutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp firrtl.LoCircuit.LoCircuit.fit.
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
 Store.acc (76103%num)(ActualRegisterLane.lane_store view)=from_nat 7 (tag op) ->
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
End DUTSRLWLocalFacts.
Module DUTSRLWLeaf.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTSLL64Bindings.pending;cbn[DUTSLL64Bindings.statements List.In];tauto.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) id expr:
 List.In(@Snode VarOrder.T id expr)DUTSLL64Bindings.statements ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)(@Snode VarOrder.T id expr).
Proof. move=>M. exact(ActualFlatEdgeView.view_nodes view _ _(DUTSLL64Bindings.pending _ M)). Qed.
Lemma type_extra {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) id:
 List.In id [::81056%num;81053%num] ->TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. have[Frontier Equations]:=DUTSRLWLocalFacts.type_facts view.
 exact(checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes [::81056%num;81053%num](Fuint 64)(ActualFlatEdgeView.view_types view)Frontier Equations Logic.eq_refl id Member).
Qed.
Theorem actual_leaf {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76103%num(ActualRegisterLane.lane_store view)=from_nat 7 37 ->
 Store.acc 81032%num(ActualRegisterLane.lane_store view)=SRLWArithmeticFacts.SRLWArithmeticFacts.unword(Store.acc 76105%num(ActualRegisterLane.lane_store view))(Store.acc 76104%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Selected.
 have C54:=DUTSRLWLocalFacts.control_value view DUTSRLWLocalFacts.SrlwOp 81057%num true Selected ltac:(cbn[DUTSRLWLocalFacts.control_fields List.In];tauto).
 have C51:=DUTSRLWLocalFacts.control_value view DUTSRLWLocalFacts.SrlwOp 81054%num false Selected ltac:(cbn[DUTSRLWLocalFacts.control_fields List.In];tauto).
 have C48:=DUTSRLWLocalFacts.control_value view DUTSRLWLocalFacts.SrlwOp 81051%num true Selected ltac:(cbn[DUTSRLWLocalFacts.control_fields List.In];tauto).
 have LT:=DUTSRLWLocalFacts.type64 view 76105%num ltac:(cbn[DUTSLL64Bindings.targets64 List.In];tauto).
 have RT:=DUTSRLWLocalFacts.type64 view 76104%num ltac:(cbn[DUTSLL64Bindings.targets64 List.In];tauto).
 have E0:=equation view 81055%num (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (76105%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E1:=equation view 81052%num (@Emux VarOrder.T (@Eref VarOrder.T (81057%num)) (@Eref VarOrder.T (81056%num)) (@Eref VarOrder.T (81055%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E2:=equation view 81047%num (@Emux VarOrder.T (@Eref VarOrder.T (81054%num)) (@Eref VarOrder.T (81053%num)) (@Eref VarOrder.T (81052%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E3:=equation view 81050%num (@Eprim_unop VarOrder.T (Uextr 4 0) (@Eref VarOrder.T (76104%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E4:=equation view 81049%num (@Eprim_unop VarOrder.T (Uextr 5 0) (@Eref VarOrder.T (76104%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E5:=equation view 81045%num (@Emux VarOrder.T (@Eref VarOrder.T (81051%num)) (@Eref VarOrder.T (81050%num)) (@Eref VarOrder.T (81049%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E6:=equation view 81032%num (@Eprim_binop VarOrder.T Bdshr (@Eref VarOrder.T 81047%num)(@Eref VarOrder.T 81045%num))ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T5 V5]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E5 Logic.eq_refl.
 have[T6 V6]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E6 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite ?LT in T0,V0.
 change(Store.acc 81055%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 76105%num(ActualRegisterLane.lane_store view))))in V0.
 have Extract:forall n word,extract n 0 word=low n.+1 word by move=>n word;rewrite -(@low_as_extract n.+1 word Logic.eq_refl).
 rewrite Extract dut_fit_uint_low low_low in V0;last reflexivity.
 have T53:=type_extra view 81056%num ltac:(cbn[List.In];tauto).
 have ZLow:=equation view 81062%num(@Eprim_unop VarOrder.T(Uextr 31 0)(@Eref VarOrder.T 76105%num))ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have[ZType ZValue]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ ZLow Logic.eq_refl.
 change(Store.acc 81062%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 76105%num(ActualRegisterLane.lane_store view))))in ZValue.
 rewrite Extract dut_fit_uint_low(low_low _ (leqnn 32))in ZValue.
 have ZCat:=equation view 81056%num(@Eprim_binop VarOrder.T Bcat(@Econst VarOrder.T(Fuint 32)(zeros 32))(@Eref VarOrder.T 81062%num))ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have[_ ZSource]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ ZCat Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in ZType.
 rewrite LoExpressionFacts.value_binary in ZSource. cbn[LoFirrtl.type_of_fexpr]in ZSource. rewrite ZType in ZSource.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ZValue in ZSource.
 have ZWidth:size(zext 32(low 32(Store.acc 76105%num(ActualRegisterLane.lane_store view))))=64 by rewrite size_zext size_low.
 change(Store.acc 81056%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(zext 32(low 32(Store.acc 76105%num(ActualRegisterLane.lane_store view)))))in ZSource.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ ZWidth)in ZSource.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V1. cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite T53 T0 in T1,V1.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C54 in V1. cbn -[LoCircuit.LoCircuit.fit zext]in V1. rewrite ?zext0 ZSource in V1.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ ZWidth)in V1.
 have T50:=type_extra view 81053%num ltac:(cbn[List.In];tauto).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V2. cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite T50 T1 in T2,V2.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C51 in V2. cbn -[LoCircuit.LoCircuit.fit zext]in V2. rewrite zext0 V1(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ ZWidth)in V2.
 cbn[LoFirrtl.type_of_fexpr]in T3,V3,T4,V4. rewrite ?RT in T3,V3,T4,V4.
 change(Store.acc 81049%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(extract 5 0(Store.acc 76104%num(ActualRegisterLane.lane_store view))))in V4.
 rewrite Extract dut_fit_uint_low low_low in V4;last reflexivity.
 change(Store.acc 81050%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(extract 4 0(Store.acc 76104%num(ActualRegisterLane.lane_store view))))in V3.
 rewrite Extract dut_fit_uint_low low_low in V3;last reflexivity.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V5. cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite T3 T4 in T5,V5.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C48 in V5. cbn -[LoCircuit.LoCircuit.fit zext]in V5. rewrite ?zext0 V3 in V5.
 have ShWidth:size(zext 1(low 5(Store.acc 76104%num(ActualRegisterLane.lane_store view))))=6 by rewrite size_zext size_low.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 6 _ ShWidth)in V5.
 rewrite LoExpressionFacts.value_binary in V6. cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite T2 T5 in T6,V6.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V2 V5 in V6.
 rewrite V6 dut_fit_uint_low. reflexivity.
Qed.

End DUTSRLWLeaf.
Module DUTSRLWOutput.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp LoCircuit.LoCircuit.fit.
Ltac member := apply DUTSLL64Bindings.pending;cbn [DUTSLL64Bindings.statements List.In];tauto.
Ltac type64 := apply DUTSRLWLocalFacts.type64;cbn [DUTSLL64Bindings.targets64 List.In];tauto.
Lemma adder_type {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 TE.vtyp 80994%num(ActualFlatEdgeView.view_types view)=Fuint 65.
Proof.
 have[Frontier Equations]:=DUTSRLWLocalFacts.type_facts view.
 exact(checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes [::80994%num](Fuint 65)(ActualFlatEdgeView.view_types view)Frontier Equations Logic.eq_refl 80994%num(or_introl Logic.eq_refl)).
Qed.
Ltac type65:=first[apply adder_type|apply DUTSRLWLocalFacts.type65;cbn[DUTSLL64Bindings.targets65 List.In];tauto].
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
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76103%num(ActualRegisterLane.lane_store view)=from_nat 7 37 ->
 Store.acc 76381%num(ActualRegisterLane.lane_store view)=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(SRLWArithmeticFacts.SRLWArithmeticFacts.unword(Store.acc 76105%num(ActualRegisterLane.lane_store view))(Store.acc 76104%num(ActualRegisterLane.lane_store view))).
Proof.
 move=>Selected.
 have Leaf:=DUTSRLWLeaf.actual_leaf view Selected.
 have Control45840:=DUTSRLWLocalFacts.control_value view DUTSRLWLocalFacts.SrlwOp 81043%num false Selected ltac:(cbn[DUTSRLWLocalFacts.control_fields List.In];tauto).
 have E45836:=mux_value view 81039%num 81043%num 81042%num 80994%num false ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45840.
 have Control45838:=DUTSRLWLocalFacts.control_value view DUTSRLWLocalFacts.SrlwOp 81041%num false Selected ltac:(cbn[DUTSRLWLocalFacts.control_fields List.In];tauto).
 have E45833:=mux_value view 81036%num 81041%num 81040%num 81039%num false ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45838.
 have Control45835:=DUTSRLWLocalFacts.control_value view DUTSRLWLocalFacts.SrlwOp 81038%num false Selected ltac:(cbn[DUTSRLWLocalFacts.control_fields List.In];tauto).
 have E45831:=mux_value view 81034%num 81038%num 81037%num 81036%num false ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45835.
 have Control45832:=DUTSRLWLocalFacts.control_value view DUTSRLWLocalFacts.SrlwOp (81035%num) false Selected ltac:(cbn [DUTSRLWLocalFacts.control_fields List.In];tauto).
 have E45828:=mux_value view (81031%num) (81035%num) (81013%num) (81034%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45832.
 have Control45830:=DUTSRLWLocalFacts.control_value view DUTSRLWLocalFacts.SrlwOp (81033%num) (true) Selected ltac:(cbn [DUTSRLWLocalFacts.control_fields List.In];tauto).
 have E45825:=mux_value view (81028%num) (81033%num) (81032%num) (81031%num) (true)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45830.
 have Control45827:=DUTSRLWLocalFacts.control_value view DUTSRLWLocalFacts.SrlwOp (81030%num) false Selected ltac:(cbn [DUTSRLWLocalFacts.control_fields List.In];tauto).
 have E45822:=mux_value view (81025%num) (81030%num) (81029%num) (81028%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45827.
 have Control45824:=DUTSRLWLocalFacts.control_value view DUTSRLWLocalFacts.SrlwOp (81027%num) false Selected ltac:(cbn [DUTSRLWLocalFacts.control_fields List.In];tauto).
 have E45818:=mux_value view (81021%num) (81027%num) (81026%num) (81025%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45824.
 have Control45820:=DUTSRLWLocalFacts.control_value view DUTSRLWLocalFacts.SrlwOp (81023%num) (false) Selected ltac:(cbn [DUTSRLWLocalFacts.control_fields List.In];tauto).
 have E45811:=mux_value view (81014%num) (81023%num) (81022%num) (81021%num) (false)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45820.
 have Control45813:=DUTSRLWLocalFacts.control_value view DUTSRLWLocalFacts.SrlwOp (81016%num) (true) Selected ltac:(cbn [DUTSRLWLocalFacts.control_fields List.In];tauto).
 have E45741:=mux_value view (80944%num) (81016%num) (81015%num) (81014%num) (true)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45813.
 have Control45637:=DUTSRLWLocalFacts.control_value view DUTSRLWLocalFacts.SrlwOp (80840%num) (false) Selected ltac:(cbn [DUTSRLWLocalFacts.control_fields List.In];tauto).
 have E45568:=mux_value view (80771%num) (80840%num) (80945%num) (80944%num) (false)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45637.
 have EqLow:=WordDUTNodes.equation view 10 81017%num _ Logic.eq_refl Logic.eq_refl.
 have[LowType LowValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EqLow Logic.eq_refl.
 have InputType:TE.vtyp 81014%num(ActualFlatEdgeView.view_types view)=Fuint 65 by type65.
 cbn[LoFirrtl.type_of_fexpr]in LowType.
 change(Store.acc 81017%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 81014%num(ActualRegisterLane.lane_store view))))in LowValue.
 have LowWidth:size(Store.acc 81017%num(ActualRegisterLane.lane_store view))=32 by rewrite LowValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[_ Word]:=Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)81017%num 81020%num 81019%num 81018%num 81015%num LowType LowWidth
 (WordDUTNodes.equation view 11 81020%num _ Logic.eq_refl Logic.eq_refl)
 (WordDUTNodes.equation view 12 81019%num _ Logic.eq_refl Logic.eq_refl)
 (WordDUTNodes.equation view 13 81018%num _ Logic.eq_refl Logic.eq_refl)
 (WordDUTNodes.equation view 14 81015%num _ Logic.eq_refl Logic.eq_refl).
 have Extract:forall word,extract 31 0 word=low 32 word.
 { move=>word. symmetry. exact(@low_as_extract 32 word Logic.eq_refl). }
 rewrite LowValue E45811 E45818 E45822 E45825 Leaf Extract
 /Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 !(low_low _ (Logic.eq_refl true:32<=65))!(low_low _ (leqnn 32))in Word.
 have LeafWidth:size(SRLWArithmeticFacts.SRLWArithmeticFacts.unword(Store.acc 76105%num(ActualRegisterLane.lane_store view))(Store.acc 76104%num(ActualRegisterLane.lane_store view)))=64 by rewrite /SRLWArithmeticFacts.SRLWArithmeticFacts.unword size_low.
 rewrite(SLLWArithmeticFacts.SLLWArithmeticFacts.low_zext_le 32 1 (SRLWArithmeticFacts.SRLWArithmeticFacts.unword(Store.acc 76105%num(ActualRegisterLane.lane_store view))(Store.acc 76104%num(ActualRegisterLane.lane_store view))) ltac:(rewrite LeafWidth;reflexivity))in Word.
 have WordFit:Store.acc 81015%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(SRLWArithmeticFacts.SRLWArithmeticFacts.unword(Store.acc 76105%num(ActualRegisterLane.lane_store view))(Store.acc 76104%num(ActualRegisterLane.lane_store view)))).
 { rewrite Word. symmetry. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. apply Word32SignExtensionFacts.Word32SignExtensionFacts.width. }
 rewrite(output_low view)E45568 E45741 WordFit !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent low_padded.
 apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. apply Word32SignExtensionFacts.Word32SignExtensionFacts.width.
Qed.
End DUTSRLWOutput.
Print Assumptions DUTSRLWOutput.selected_output.
Module DUTSRAWLocalFacts.

Inductive operation := SrawOp.
Definition tag(op:operation):nat:=45.
Definition control_nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_17467;lo_module_0_stmt_17469;lo_module_0_stmt_17471;lo_module_0_stmt_17475;lo_module_0_stmt_17486;lo_module_0_stmt_17488;lo_module_0_stmt_17490;lo_module_0_stmt_17492;lo_module_0_stmt_17494;lo_module_0_stmt_17496;lo_module_0_stmt_17498;lo_module_0_stmt_17500;lo_module_0_stmt_17502;lo_module_0_stmt_17513].
Definition frontier op:=[::(76103%num,(Fuint 7,from_nat 7(tag op)))].
Definition control_fields(op:operation):seq(VarOrder.T*bool):=[::(81057%num,false);(81054%num,true);(81051%num,true);(81043%num,false);(81041%num,false);(81038%num,false);(81035%num,false);(81033%num,false);(81030%num,false);(81027%num,false);(81023%num,true);(81016%num,true);(80840%num,false)].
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
Local Opaque UpdatedNutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp firrtl.LoCircuit.LoCircuit.fit.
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
 Store.acc (76103%num)(ActualRegisterLane.lane_store view)=from_nat 7 (tag op) ->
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
End DUTSRAWLocalFacts.
Module DUTSRAWLeaf.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTSLL64Bindings.pending;cbn[DUTSLL64Bindings.statements List.In];tauto.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) id expr:
 List.In(@Snode VarOrder.T id expr)DUTSLL64Bindings.statements ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)(@Snode VarOrder.T id expr).
Proof. move=>M. exact(ActualFlatEdgeView.view_nodes view _ _(DUTSLL64Bindings.pending _ M)). Qed.
Lemma type_extra {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) id:
 List.In id [::81056%num;81053%num] ->TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. have[Frontier Equations]:=DUTSRAWLocalFacts.type_facts view.
 exact(checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes [::81056%num;81053%num](Fuint 64)(ActualFlatEdgeView.view_types view)Frontier Equations Logic.eq_refl id Member).
Qed.
Theorem actual_leaf {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76103%num(ActualRegisterLane.lane_store view)=from_nat 7 45 ->
 Store.acc 81022%num(ActualRegisterLane.lane_store view)=SRAWArithmeticFacts.SRAWArithmeticFacts.unword(Store.acc 76105%num(ActualRegisterLane.lane_store view))(Store.acc 76104%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Selected.
 have C54:=DUTSRAWLocalFacts.control_value view DUTSRAWLocalFacts.SrawOp 81057%num false Selected ltac:(cbn[DUTSRAWLocalFacts.control_fields List.In];tauto).
 have C51:=DUTSRAWLocalFacts.control_value view DUTSRAWLocalFacts.SrawOp 81054%num true Selected ltac:(cbn[DUTSRAWLocalFacts.control_fields List.In];tauto).
 have C48:=DUTSRAWLocalFacts.control_value view DUTSRAWLocalFacts.SrawOp 81051%num true Selected ltac:(cbn[DUTSRAWLocalFacts.control_fields List.In];tauto).
 have LT:=DUTSRAWLocalFacts.type64 view 76105%num ltac:(cbn[DUTSLL64Bindings.targets64 List.In];tauto).
 have RT:=DUTSRAWLocalFacts.type64 view 76104%num ltac:(cbn[DUTSLL64Bindings.targets64 List.In];tauto).
 have E0:=equation view 81055%num (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (76105%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E1:=equation view 81052%num (@Emux VarOrder.T (@Eref VarOrder.T (81057%num)) (@Eref VarOrder.T (81056%num)) (@Eref VarOrder.T (81055%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E2:=equation view 81047%num (@Emux VarOrder.T (@Eref VarOrder.T (81054%num)) (@Eref VarOrder.T (81053%num)) (@Eref VarOrder.T (81052%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E3:=equation view 81050%num (@Eprim_unop VarOrder.T (Uextr 4 0) (@Eref VarOrder.T (76104%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E4:=equation view 81049%num (@Eprim_unop VarOrder.T (Uextr 5 0) (@Eref VarOrder.T (76104%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E5:=equation view 81045%num (@Emux VarOrder.T (@Eref VarOrder.T (81051%num)) (@Eref VarOrder.T (81050%num)) (@Eref VarOrder.T (81049%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E6:=equation view 81046%num (@Ecast VarOrder.T AsSInt (@Eref VarOrder.T (81047%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E7:=equation view 81044%num (@Eprim_binop VarOrder.T Bdshr (@Eref VarOrder.T (81046%num)) (@Eref VarOrder.T (81045%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have E8:=equation view 81022%num (@Ecast VarOrder.T AsUInt (@Eref VarOrder.T (81044%num))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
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
 change(Store.acc 81055%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 76105%num(ActualRegisterLane.lane_store view))))in V0.
 have Extract:forall n word,extract n 0 word=low n.+1 word by move=>n word;rewrite -(@low_as_extract n.+1 word Logic.eq_refl).
 rewrite Extract dut_fit_uint_low low_low in V0;last reflexivity.
 have T53:=type_extra view 81056%num ltac:(cbn[List.In];tauto).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V1. cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite T53 T0 in T1,V1.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C54 in V1. cbn -[LoCircuit.LoCircuit.fit zext]in V1. rewrite zext0 V0 dut_fit_uint_low low_low in V1;last reflexivity.
 have T50:=type_extra view 81053%num ltac:(cbn[List.In];tauto).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V2. cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite T50 T1 in T2,V2.
 have LowNode:=equation view 81058%num(@Eprim_unop VarOrder.T(Uextr 31 0)(@Eref VarOrder.T 76105%num))ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto).
 have[LowType LowValue]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ LowNode Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in LowType.
 change(Store.acc 81058%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 76105%num(ActualRegisterLane.lane_store view))))in LowValue.
 have LowWidth:size(Store.acc 81058%num(ActualRegisterLane.lane_store view))=32 by rewrite LowValue dut_fit_uint_low size_low.
 have[_ Word]:=Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)81058%num 81061%num 81060%num 81059%num 81053%num LowType LowWidth
 (WordDUTNodes.equation view 8 81061%num _ Logic.eq_refl Logic.eq_refl)
 (WordDUTNodes.equation view 9 81060%num _ Logic.eq_refl Logic.eq_refl)
 (equation view 81059%num(@Emux VarOrder.T(@Eref VarOrder.T 81060%num)(@Econst VarOrder.T(Fuint 32)(ones 32))(@Econst VarOrder.T(Fuint 32)(zeros 32))) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto))
 (equation view 81053%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 81059%num)(@Eref VarOrder.T 81058%num)) ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto)).
 rewrite LowValue Extract dut_fit_uint_low(low_low _ (leqnn 32)) /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(low_low _ (leqnn 32))in Word.
 have WordWidth:size(sext 32(low 32(Store.acc 76105%num(ActualRegisterLane.lane_store view))))=64 by rewrite size_sext size_low.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C51 in V2. cbn -[LoCircuit.LoCircuit.fit zext]in V2.
 rewrite zext0 Word(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ WordWidth)in V2.
 cbn[LoFirrtl.type_of_fexpr]in T3,V3,T4,V4. rewrite ?RT in T3,V3,T4,V4.
 change(Store.acc 81049%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(extract 5 0(Store.acc 76104%num(ActualRegisterLane.lane_store view))))in V4.
 rewrite Extract dut_fit_uint_low low_low in V4;last reflexivity.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V5. cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite T3 T4 in T5,V5.
 change(Store.acc 81050%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(extract 4 0(Store.acc 76104%num(ActualRegisterLane.lane_store view))))in V3.
 rewrite Extract dut_fit_uint_low(low_low _ (leqnn 5))in V3.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref C48 in V5. cbn -[LoCircuit.LoCircuit.fit zext]in V5. rewrite ?zext0 V3 in V5.
 have ShWidth:size(zext 1(low 5(Store.acc 76104%num(ActualRegisterLane.lane_store view))))=6 by rewrite size_zext size_low.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 6 _ ShWidth)in V5.
 cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite T2 in T6,V6.
 change(Store.acc 81046%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc 81047%num(ActualRegisterLane.lane_store view)))in V6.
 rewrite V2(NutProof.SignedShift64Facts.SignedShift64Facts.fit_signed64 _ WordWidth)in V6.
 rewrite LoExpressionFacts.value_binary in V7. cbn[LoFirrtl.type_of_fexpr]in T7,V7. rewrite T6 T5 in T7,V7.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V6 V5 in V7.
 have ShiftWidth:size(LoFirrtl.ebinop_op Bdshr(Fsint 64)(Fuint 6)(sext 32(low 32(Store.acc 76105%num(ActualRegisterLane.lane_store view))))(zext 1(low 5(Store.acc 76104%num(ActualRegisterLane.lane_store view)))))=64 by rewrite /LoFirrtl.ebinop_op size_sarB size_sext size_low.
 rewrite(NutProof.SignedShift64Facts.SignedShift64Facts.fit_signed64 _ ShiftWidth)in V7.
 cbn[LoFirrtl.type_of_fexpr]in V8. rewrite T7 in V8.
 change(Store.acc 81022%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 81044%num(ActualRegisterLane.lane_store view)))in V8.
 rewrite V8 V7 dut_fit_uint_low;try reflexivity.
 all:repeat constructor.
Qed.

End DUTSRAWLeaf.
Module DUTSRAWOutput.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp LoCircuit.LoCircuit.fit.
Ltac member := apply DUTSLL64Bindings.pending;cbn [DUTSLL64Bindings.statements List.In];tauto.
Ltac type64 := apply DUTSRAWLocalFacts.type64;cbn [DUTSLL64Bindings.targets64 List.In];tauto.
Lemma adder_type {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 TE.vtyp 80994%num(ActualFlatEdgeView.view_types view)=Fuint 65.
Proof.
 have[Frontier Equations]:=DUTSRAWLocalFacts.type_facts view.
 exact(checked_type_targets_sound DUTSLL64Bindings.type_frontier DUTSLL64Bindings.type_nodes [::80994%num](Fuint 65)(ActualFlatEdgeView.view_types view)Frontier Equations Logic.eq_refl 80994%num(or_introl Logic.eq_refl)).
Qed.
Ltac type65:=first[apply adder_type|apply DUTSRAWLocalFacts.type65;cbn[DUTSLL64Bindings.targets65 List.In];tauto].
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
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76103%num(ActualRegisterLane.lane_store view)=from_nat 7 45 ->
 Store.acc 76381%num(ActualRegisterLane.lane_store view)=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(SRAWArithmeticFacts.SRAWArithmeticFacts.unword(Store.acc 76105%num(ActualRegisterLane.lane_store view))(Store.acc 76104%num(ActualRegisterLane.lane_store view))).
Proof.
 move=>Selected.
 have Leaf:=DUTSRAWLeaf.actual_leaf view Selected.
 have Control45840:=DUTSRAWLocalFacts.control_value view DUTSRAWLocalFacts.SrawOp 81043%num false Selected ltac:(cbn[DUTSRAWLocalFacts.control_fields List.In];tauto).
 have E45836:=mux_value view 81039%num 81043%num 81042%num 80994%num false ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45840.
 have Control45838:=DUTSRAWLocalFacts.control_value view DUTSRAWLocalFacts.SrawOp 81041%num false Selected ltac:(cbn[DUTSRAWLocalFacts.control_fields List.In];tauto).
 have E45833:=mux_value view 81036%num 81041%num 81040%num 81039%num false ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45838.
 have Control45835:=DUTSRAWLocalFacts.control_value view DUTSRAWLocalFacts.SrawOp 81038%num false Selected ltac:(cbn[DUTSRAWLocalFacts.control_fields List.In];tauto).
 have E45831:=mux_value view 81034%num 81038%num 81037%num 81036%num false ltac:(cbn[DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45835.
 have Control45832:=DUTSRAWLocalFacts.control_value view DUTSRAWLocalFacts.SrawOp (81035%num) false Selected ltac:(cbn [DUTSRAWLocalFacts.control_fields List.In];tauto).
 have E45828:=mux_value view (81031%num) (81035%num) (81013%num) (81034%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45832.
 have Control45830:=DUTSRAWLocalFacts.control_value view DUTSRAWLocalFacts.SrawOp (81033%num) (false) Selected ltac:(cbn [DUTSRAWLocalFacts.control_fields List.In];tauto).
 have E45825:=mux_value view (81028%num) (81033%num) (81032%num) (81031%num) (false)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45830.
 have Control45827:=DUTSRAWLocalFacts.control_value view DUTSRAWLocalFacts.SrawOp (81030%num) false Selected ltac:(cbn [DUTSRAWLocalFacts.control_fields List.In];tauto).
 have E45822:=mux_value view (81025%num) (81030%num) (81029%num) (81028%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45827.
 have Control45824:=DUTSRAWLocalFacts.control_value view DUTSRAWLocalFacts.SrawOp (81027%num) false Selected ltac:(cbn [DUTSRAWLocalFacts.control_fields List.In];tauto).
 have E45818:=mux_value view (81021%num) (81027%num) (81026%num) (81025%num) false
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45824.
 have Control45820:=DUTSRAWLocalFacts.control_value view DUTSRAWLocalFacts.SrawOp (81023%num) (true) Selected ltac:(cbn [DUTSRAWLocalFacts.control_fields List.In];tauto).
 have E45811:=mux_value view (81014%num) (81023%num) (81022%num) (81021%num) (true)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45820.
 have Control45813:=DUTSRAWLocalFacts.control_value view DUTSRAWLocalFacts.SrawOp (81016%num) (true) Selected ltac:(cbn [DUTSRAWLocalFacts.control_fields List.In];tauto).
 have E45741:=mux_value view (80944%num) (81016%num) (81015%num) (81014%num) (true)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45813.
 have Control45637:=DUTSRAWLocalFacts.control_value view DUTSRAWLocalFacts.SrawOp (80840%num) (false) Selected ltac:(cbn [DUTSRAWLocalFacts.control_fields List.In];tauto).
 have E45568:=mux_value view (80771%num) (80840%num) (80945%num) (80944%num) (false)
 ltac:(cbn [DUTSLL64Bindings.statements List.In];tauto) ltac:(type64) ltac:(type65) Control45637.
 have EqLow:=WordDUTNodes.equation view 10 81017%num _ Logic.eq_refl Logic.eq_refl.
 have[LowType LowValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EqLow Logic.eq_refl.
 have InputType:TE.vtyp 81014%num(ActualFlatEdgeView.view_types view)=Fuint 65 by type65.
 cbn[LoFirrtl.type_of_fexpr]in LowType.
 change(Store.acc 81017%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 81014%num(ActualRegisterLane.lane_store view))))in LowValue.
 have LowWidth:size(Store.acc 81017%num(ActualRegisterLane.lane_store view))=32 by rewrite LowValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[_ Word]:=Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)81017%num 81020%num 81019%num 81018%num 81015%num LowType LowWidth
 (WordDUTNodes.equation view 11 81020%num _ Logic.eq_refl Logic.eq_refl)
 (WordDUTNodes.equation view 12 81019%num _ Logic.eq_refl Logic.eq_refl)
 (WordDUTNodes.equation view 13 81018%num _ Logic.eq_refl Logic.eq_refl)
 (WordDUTNodes.equation view 14 81015%num _ Logic.eq_refl Logic.eq_refl).
 have Extract:forall word,extract 31 0 word=low 32 word.
 { move=>word. symmetry. exact(@low_as_extract 32 word Logic.eq_refl). }
 rewrite LowValue E45811 Leaf Extract
 /Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 !(low_low _ (Logic.eq_refl true:32<=65))!(low_low _ (leqnn 32))in Word.
 have LeafWidth:size(SRAWArithmeticFacts.SRAWArithmeticFacts.unword(Store.acc 76105%num(ActualRegisterLane.lane_store view))(Store.acc 76104%num(ActualRegisterLane.lane_store view)))=64 by rewrite /SRAWArithmeticFacts.SRAWArithmeticFacts.unword size_low.
 rewrite(SLLWArithmeticFacts.SLLWArithmeticFacts.low_zext_le 32 1 (SRAWArithmeticFacts.SRAWArithmeticFacts.unword(Store.acc 76105%num(ActualRegisterLane.lane_store view))(Store.acc 76104%num(ActualRegisterLane.lane_store view))) ltac:(rewrite LeafWidth;reflexivity))in Word.
 have WordFit:Store.acc 81015%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(SRAWArithmeticFacts.SRAWArithmeticFacts.unword(Store.acc 76105%num(ActualRegisterLane.lane_store view))(Store.acc 76104%num(ActualRegisterLane.lane_store view)))).
 { rewrite Word. symmetry. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. apply Word32SignExtensionFacts.Word32SignExtensionFacts.width. }
 rewrite(output_low view)E45568 E45741 WordFit !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent low_padded.
 apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. apply Word32SignExtensionFacts.Word32SignExtensionFacts.width.
Qed.
End DUTSRAWOutput.
Print Assumptions DUTSRAWOutput.selected_output.
