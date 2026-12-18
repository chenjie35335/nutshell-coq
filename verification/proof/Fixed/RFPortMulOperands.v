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
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets TypeFlowCertificates LoExpressionFacts LoRFInitializationFacts MUL64Arithmetic.
From NutFixed Require Import DUTAdd64Cone RFPortBitwise.
From NutFixed Require Import RFPortMul.
Module MDUInputPortsBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_23533;lo_module_0_stmt_23534;lo_module_0_stmt_23535;lo_module_0_stmt_23467;lo_module_0_stmt_23468].
Definition positions : seq nat := [::23533;23534;23535;23467;23468].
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
   + move=> i Index. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter_certificate Member).
Qed.
End MDUInputPortsBindings.
Module DUTMULInputLookupBindings.

Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_19055;lo_module_0_stmt_19056;lo_module_0_stmt_19057;lo_module_0_stmt_19058;lo_module_0_stmt_19059;lo_module_0_stmt_19060;lo_module_0_stmt_19061;lo_module_0_stmt_19062;lo_module_0_stmt_19063;lo_module_0_stmt_19064;lo_module_0_stmt_19065;lo_module_0_stmt_19066;lo_module_0_stmt_19067;lo_module_0_stmt_19068;lo_module_0_stmt_19069;lo_module_0_stmt_19070;lo_module_0_stmt_19071;lo_module_0_stmt_19072;lo_module_0_stmt_19073;lo_module_0_stmt_19074;lo_module_0_stmt_19075;lo_module_0_stmt_19076;lo_module_0_stmt_19077;lo_module_0_stmt_19078;lo_module_0_stmt_19079;lo_module_0_stmt_19080;lo_module_0_stmt_19081;lo_module_0_stmt_19082;lo_module_0_stmt_19083;lo_module_0_stmt_19084;lo_module_0_stmt_19085;lo_module_0_stmt_19086;lo_module_0_stmt_19087;lo_module_0_stmt_19088;lo_module_0_stmt_19089;lo_module_0_stmt_19142;lo_module_0_stmt_19143;lo_module_0_stmt_19151;lo_module_0_stmt_19152].
Definition positions : seq nat := [::19055;19056;19057;19058;19059;19060;19061;19062;19063;19064;19065;19066;19067;19068;19069;19070;19071;19072;19073;19074;19075;19076;19077;19078;19079;19080;19081;19082;19083;19084;19085;19086;19087;19088;19089;19142;19143;19151;19152].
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
Definition wires : seq(VarOrder.T*fgtyp):=[::(76045%num,Fuint 7);(76047%num,Fuint 64);(76046%num,Fuint 64);(79615%num,Fuint 65);(79613%num,Fuint 65)].

Definition type_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_19055;lo_module_0_stmt_19056;lo_module_0_stmt_19057;lo_module_0_stmt_19058;lo_module_0_stmt_19059;lo_module_0_stmt_19060;lo_module_0_stmt_19061;lo_module_0_stmt_19062;lo_module_0_stmt_19063;lo_module_0_stmt_19064;lo_module_0_stmt_19065;lo_module_0_stmt_19066;lo_module_0_stmt_19067;lo_module_0_stmt_19068;lo_module_0_stmt_19069;lo_module_0_stmt_19070;lo_module_0_stmt_19071;lo_module_0_stmt_19072;lo_module_0_stmt_19073;lo_module_0_stmt_19074;lo_module_0_stmt_19075;lo_module_0_stmt_19076;lo_module_0_stmt_19077;lo_module_0_stmt_19078;lo_module_0_stmt_19079;lo_module_0_stmt_19080;lo_module_0_stmt_19081;lo_module_0_stmt_19082;lo_module_0_stmt_19083;lo_module_0_stmt_19084;lo_module_0_stmt_19085;lo_module_0_stmt_19086;lo_module_0_stmt_19087;lo_module_0_stmt_19088;lo_module_0_stmt_19089;lo_module_0_stmt_19142;lo_module_0_stmt_19143].
Definition type_frontier := wires.
Definition targets65:seq VarOrder.T:=[::79703%num;79701%num;79699%num;79697%num;79696%num;79695%num;79693%num;79691%num;79694%num;79692%num;79626%num;79687%num;79685%num;79683%num;79681%num;79680%num;79679%num;79677%num;79675%num;79678%num;79676%num;79625%num;79614%num;79612%num].
Lemma certificate65:check_type_targets targets65(Fuint 65)(propagate_node_types type_nodes(frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets1:seq VarOrder.T:=[::79704%num;79702%num;79700%num;79698%num;79688%num;79686%num;79684%num;79682%num].
Lemma certificate1:check_type_targets targets1(Fuint 1)(propagate_node_types type_nodes(frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets7:seq VarOrder.T:=[::76045%num].
Lemma certificate7:check_type_targets targets7(Fuint 7)(propagate_node_types type_nodes(frontier_type_table type_frontier))=true.
Proof. vm_compute. reflexivity. Qed.
End DUTMULInputLookupBindings.
Module DUTMULInputLookupTypes.
Definition typed_fields : seq(VarOrder.T*fgtyp):=[::(76045%num,Fuint 7);(76047%num,Fuint 64);(76046%num,Fuint 64);(79615%num,Fuint 65);(79613%num,Fuint 65)].
Lemma initial_types : all DUTALUBitwise64WireTypes.wire_initial_check typed_fields=true.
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
 cbn [DUTALUBitwise64WireTypes.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
Qed.
End DUTMULInputLookupTypes.
Module DUTMULInputLookupFacts.







Inductive operation := MulOp.
Definition tag(op:operation):nat:=0.
Definition control_nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_19055;lo_module_0_stmt_19062;lo_module_0_stmt_19063;lo_module_0_stmt_19064;lo_module_0_stmt_19065;lo_module_0_stmt_19073;lo_module_0_stmt_19079;lo_module_0_stmt_19080;lo_module_0_stmt_19081;lo_module_0_stmt_19082].
Definition frontier op:=[::(76045%num,(Fuint 7,from_nat 7(tag op)))].
Definition control_fields(op:operation):seq(VarOrder.T*bool):=[::(79704%num,true);(79702%num,false);(79700%num,false);(79698%num,false);(79688%num,true);(79686%num,false);(79684%num,false);(79682%num,false)].
Lemma type_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) DUTMULInputLookupBindings.type_nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_included : List.Forall (fun st=>List.In st DUTMULInputLookupBindings.statements) DUTMULInputLookupBindings.type_nodes.
Proof. unfold DUTMULInputLookupBindings.type_nodes. repeat (apply List.Forall_cons;[cbn [DUTMULInputLookupBindings.statements List.In];tauto|]). constructor. Qed.
Lemma control_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) control_nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_included : List.Forall (fun st=>List.In st DUTMULInputLookupBindings.statements) control_nodes.
Proof. unfold control_nodes. repeat (apply List.Forall_cons;[cbn [DUTMULInputLookupBindings.statements List.In];tauto|]). constructor. Qed.
Lemma control_certificate op : all (fun field=>NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target field.1 (Fuint 1) [::field.2]
 (NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier op) control_nodes)) (control_fields op)=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Local Opaque FixedNutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp firrtl.LoCircuit.LoCircuit.fit.
Lemma wire_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) DUTMULInputLookupBindings.wires ->
 TE.vtyp identifier (ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 exact (DUTMULInputLookupTypes.field_type view identifier typ Member).
Qed.
Lemma actual_nodes {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) nodes :
 all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true ->
 List.Forall (fun st=>List.In st DUTMULInputLookupBindings.statements) nodes ->
 List.Forall (NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::] (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)) nodes.
Proof.
 move=> Tags Included. apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Tags Member.
 have InB:=(proj1 (List.Forall_forall _ _) Included) st Member.
 have Pending:=DUTMULInputLookupBindings.pending st InB. destruct st; try discriminate Tag.
 exact (ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Lemma type_facts {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (ActualFlatEdgeView.view_types view) DUTMULInputLookupBindings.type_frontier /\
 List.Forall (type_node_equation (ActualFlatEdgeView.view_types view)) DUTMULInputLookupBindings.type_nodes.
Proof.
 split.
 - apply List.Forall_forall. move=> [id typ] Member. exact (wire_type view id typ Member).
 - apply (formal_node_equations_give_type_equations choices phase [::] (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)).
   exact (actual_nodes view DUTMULInputLookupBindings.type_nodes type_tags type_included).
Qed.
Lemma type65 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTMULInputLookupBindings.targets65 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 65.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTMULInputLookupBindings.type_frontier DUTMULInputLookupBindings.type_nodes DUTMULInputLookupBindings.targets65 (Fuint 65) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTMULInputLookupBindings.certificate65 identifier Member).
Qed.
Lemma type1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTMULInputLookupBindings.targets1 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTMULInputLookupBindings.type_frontier DUTMULInputLookupBindings.type_nodes DUTMULInputLookupBindings.targets1 (Fuint 1) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTMULInputLookupBindings.certificate1 identifier Member).
Qed.
Lemma type7 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier DUTMULInputLookupBindings.targets7 -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint 7.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound DUTMULInputLookupBindings.type_frontier DUTMULInputLookupBindings.type_nodes DUTMULInputLookupBindings.targets7 (Fuint 7) (ActualFlatEdgeView.view_types view) Frontiers Equations DUTMULInputLookupBindings.certificate7 identifier Member).
Qed.
Theorem control_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) op identifier bit :
 Store.acc (76045%num)(ActualRegisterLane.lane_store view)=from_nat 7 (tag op) ->
 List.In (identifier,bit) (control_fields op) -> Store.acc identifier (ActualRegisterLane.lane_store view)=[::bit].
Proof.
 move=> Selected Member.
 have Frontiers:NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)(frontier op).
 { constructor; last constructor. split; last exact Selected.
   apply (type7 view). cbn [DUTMULInputLookupBindings.targets7 List.In];tauto. }
 have Equations:=actual_nodes view control_nodes control_tags control_included.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (control_certificate op) Member.
 exact (proj2 (NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] (ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) Frontiers Equations Check)).
Qed.
End DUTMULInputLookupFacts.
Module DUTMULInputLookup.






Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp LoCircuit.LoCircuit.fit.
Ltac member:=cbn[DUTMULInputLookupBindings.statements List.In];tauto.
Ltac wide:=apply DUTMULInputLookupFacts.type65;cbn[DUTMULInputLookupBindings.targets65 List.In];tauto.
Lemma or_zero_fit word:orB(LoCircuit.LoCircuit.fit(Fuint 65)word)(zeros 65)=LoCircuit.LoCircuit.fit(Fuint 65)word.
Proof. have Width:size(LoCircuit.LoCircuit.fit(Fuint 65)word)=65 by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Z:=orB0(LoCircuit.LoCircuit.fit(Fuint 65)word). rewrite Width in Z. exact Z. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma equation sink body:List.In(@Snode VarOrder.T sink body)DUTMULInputLookupBindings.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)sink body.
Proof. move=>Member. exact(ActualFlatEdgeView.view_nodes view _ _(DUTMULInputLookupBindings.pending _ Member)). Qed.
Lemma reference sink source:
 TE.vtyp source(ActualFlatEdgeView.view_types view)=Fuint 65 ->
 List.In(@Snode VarOrder.T sink(@Eref VarOrder.T source))DUTMULInputLookupBindings.statements ->
 Store.acc sink(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc source(ActualRegisterLane.lane_store view)).
Proof.
 move=>Typ Member. have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(equation sink _ Member)(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite Typ NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. exact Value.
Qed.
Lemma mux_literal sink guard lhs flag:
 TE.vtyp lhs(ActualFlatEdgeView.view_types view)=Fuint 65 ->
 Store.acc guard(ActualRegisterLane.lane_store view)=[::flag] ->
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T lhs)(@Econst VarOrder.T(Fuint 1)[::false])))DUTMULInputLookupBindings.statements ->
 Store.acc sink(ActualRegisterLane.lane_store view)=if flag then LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc lhs(ActualRegisterLane.lane_store view))else zeros 65.
Proof.
 move=>LT Guard Member. have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(equation sink _ Member)(erefl true).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Guard in Value.
 destruct flag.
 - change(Store.acc sink(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(zext 0(Store.acc lhs(ActualRegisterLane.lane_store view))))in Value. rewrite zext0 in Value. exact Value.
 - exact Value.
Qed.
Lemma or_value sink lhs rhs:
 TE.vtyp lhs(ActualFlatEdgeView.view_types view)=Fuint 65 ->
 TE.vtyp rhs(ActualFlatEdgeView.view_types view)=Fuint 65 ->
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)))DUTMULInputLookupBindings.statements ->
 Store.acc sink(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(orB(Store.acc lhs(ActualRegisterLane.lane_store view))(Store.acc rhs(ActualRegisterLane.lane_store view))).
Proof.
 move=>LT RT Member. have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(equation sink _ Member)(erefl true).
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LT RT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 change(Store.acc sink(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(orB(zext 0(Store.acc lhs(ActualRegisterLane.lane_store view)))(zext 0(Store.acc rhs(ActualRegisterLane.lane_store view)))))in Value.
 rewrite !zext0 in Value. exact Value.
Qed.
Lemma cat_zero sink source:
 TE.vtyp source(ActualFlatEdgeView.view_types view)=Fuint 64 ->
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bcat(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T source)))DUTMULInputLookupBindings.statements ->
 Store.acc sink(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(zext 1(Store.acc source(ActualRegisterLane.lane_store view))).
Proof.
 move=>ST Member. have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(equation sink _ Member)(erefl true).
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ST NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 exact Value.
Qed.
Theorem actual_inputs :
 Store.acc 76045%num(ActualRegisterLane.lane_store view)=from_nat 7 0 ->
 low 64(Store.acc 79615%num(ActualRegisterLane.lane_store view))=low 64(Store.acc 76047%num(ActualRegisterLane.lane_store view)) /\
 low 64(Store.acc 79613%num(ActualRegisterLane.lane_store view))=low 64(Store.acc 76046%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Function.
 have C44489:=DUTMULInputLookupFacts.control_value view DUTMULInputLookupFacts.MulOp 79704%num true Function ltac:(cbn[DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44481:=mux_literal 79696%num 79704%num 79703%num true ltac:(wide) C44489 ltac:(member).
 have C44487:=DUTMULInputLookupFacts.control_value view DUTMULInputLookupFacts.MulOp 79702%num false Function ltac:(cbn[DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44480:=mux_literal 79695%num 79702%num 79701%num false ltac:(wide) C44487 ltac:(member).
 have C44485:=DUTMULInputLookupFacts.control_value view DUTMULInputLookupFacts.MulOp 79700%num false Function ltac:(cbn[DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44478:=mux_literal 79693%num 79700%num 79699%num false ltac:(wide) C44485 ltac:(member).
 have C44483:=DUTMULInputLookupFacts.control_value view DUTMULInputLookupFacts.MulOp 79698%num false Function ltac:(cbn[DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44476:=mux_literal 79691%num 79698%num 79697%num false ltac:(wide) C44483 ltac:(member).
 have O44479:=or_value 79694%num 79696%num 79695%num ltac:(wide) ltac:(wide) ltac:(member).
 have O44477:=or_value 79692%num 79694%num 79693%num ltac:(wide) ltac:(wide) ltac:(member).
 have O44411:=or_value 79626%num 79692%num 79691%num ltac:(wide) ltac:(wide) ltac:(member).
 have Alias44399:=reference 79614%num 79626%num ltac:(wide) ltac:(member).
 have PT44400:=DUTMULInputLookupTypes.field_type view 79615%num(Fuint 65) ltac:(cbn[DUTMULInputLookupTypes.typed_fields List.In];tauto).
 have Port44400:=ActualRegisterLane.lane_reference_connection view 79615%num 79614%num 65 ltac:(apply DUTMULInputLookupBindings.pending;member) PT44400.
 have ST41549:=DUTMULInputLookupTypes.field_type view 76047%num(Fuint 64) ltac:(cbn[DUTMULInputLookupTypes.typed_fields List.In];tauto).
 have Cat41549:=cat_zero 79703%num 76047%num ST41549 ltac:(member).
 have Result41549:low 64(Store.acc 79615%num(ActualRegisterLane.lane_store view))=low 64(zext 1(Store.acc 76047%num(ActualRegisterLane.lane_store view))).
 { rewrite Port44400 Alias44399 O44411 O44477 O44479 M44481 M44480 M44478 M44476 !or_zero_fit !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent Cat41549 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !low_low;reflexivity. }
 have C44473:=DUTMULInputLookupFacts.control_value view DUTMULInputLookupFacts.MulOp 79688%num true Function ltac:(cbn[DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44465:=mux_literal 79680%num 79688%num 79687%num true ltac:(wide) C44473 ltac:(member).
 have C44471:=DUTMULInputLookupFacts.control_value view DUTMULInputLookupFacts.MulOp 79686%num false Function ltac:(cbn[DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44464:=mux_literal 79679%num 79686%num 79685%num false ltac:(wide) C44471 ltac:(member).
 have C44469:=DUTMULInputLookupFacts.control_value view DUTMULInputLookupFacts.MulOp 79684%num false Function ltac:(cbn[DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44462:=mux_literal 79677%num 79684%num 79683%num false ltac:(wide) C44469 ltac:(member).
 have C44467:=DUTMULInputLookupFacts.control_value view DUTMULInputLookupFacts.MulOp 79682%num false Function ltac:(cbn[DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44460:=mux_literal 79675%num 79682%num 79681%num false ltac:(wide) C44467 ltac:(member).
 have O44463:=or_value 79678%num 79680%num 79679%num ltac:(wide) ltac:(wide) ltac:(member).
 have O44461:=or_value 79676%num 79678%num 79677%num ltac:(wide) ltac:(wide) ltac:(member).
 have O44410:=or_value 79625%num 79676%num 79675%num ltac:(wide) ltac:(wide) ltac:(member).
 have Alias44397:=reference 79612%num 79625%num ltac:(wide) ltac:(member).
 have PT44398:=DUTMULInputLookupTypes.field_type view 79613%num(Fuint 65) ltac:(cbn[DUTMULInputLookupTypes.typed_fields List.In];tauto).
 have Port44398:=ActualRegisterLane.lane_reference_connection view 79613%num 79612%num 65 ltac:(apply DUTMULInputLookupBindings.pending;member) PT44398.
 have ST41548:=DUTMULInputLookupTypes.field_type view 76046%num(Fuint 64) ltac:(cbn[DUTMULInputLookupTypes.typed_fields List.In];tauto).
 have Cat41548:=cat_zero 79687%num 76046%num ST41548 ltac:(member).
 have Result41548:low 64(Store.acc 79613%num(ActualRegisterLane.lane_store view))=low 64(zext 1(Store.acc 76046%num(ActualRegisterLane.lane_store view))).
 { rewrite Port44398 Alias44397 O44410 O44461 O44463 M44465 M44464 M44462 M44460 !or_zero_fit !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent Cat41548 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !low_low;reflexivity. }
 split.
 - rewrite Result41549. apply to_Zpos_inj_ss;first by rewrite !size_low.
   rewrite -!(@to_Zpos_mod_pow2 _ 64) to_Zpos_zext;reflexivity.
 - rewrite Result41548. apply to_Zpos_inj_ss;first by rewrite !size_low.
   rewrite -!(@to_Zpos_mod_pow2 _ 64) to_Zpos_zext;reflexivity.
Qed.
End Actual.
End DUTMULInputLookup.
Module DUTMULHighInputLookup.







Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp LoCircuit.LoCircuit.fit.
Ltac member:=cbn[DUTMULInputLookupBindings.statements List.In];tauto.
Ltac wide:=apply DUTMULInputLookupFacts.type65;cbn[DUTMULInputLookupBindings.targets65 List.In];tauto.

Definition mode op:=DUTMULHighResultFacts.tag op.
Definition flag op n:bool:=mode op==n.
Definition left_signed op:=match op with DUTMULHighResultFacts.UnsignedUnsigned=>false|_=>true end.
Definition right_signed op:=match op with DUTMULHighResultFacts.SignedSigned=>true|_=>false end.
Definition encode signed word:=if signed then sext 1 word else zext 1 word.
Definition left_leaf op:VarOrder.T:=match op with DUTMULHighResultFacts.SignedSigned=>79701%num|DUTMULHighResultFacts.SignedUnsigned=>79699%num|DUTMULHighResultFacts.UnsignedUnsigned=>79697%num end.
Definition right_leaf op:VarOrder.T:=match op with DUTMULHighResultFacts.SignedSigned=>79685%num|DUTMULHighResultFacts.SignedUnsigned=>79683%num|DUTMULHighResultFacts.UnsignedUnsigned=>79681%num end.
Definition frontier op:=[::(76045%num,(Fuint 7,from_nat 7(mode op)))].
Definition fields op:seq(VarOrder.T*bool):=[::(79704%num,flag op 0);(79702%num,flag op 1);(79700%num,flag op 2);(79698%num,flag op 3);(79688%num,flag op 0);(79686%num,flag op 1);(79684%num,flag op 2);(79682%num,flag op 3)].
Lemma certificate op:all(fun field=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target field.1(Fuint 1)[::field.2]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier op)DUTMULInputLookupFacts.control_nodes))(fields op)=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma fit_zero:LoCircuit.LoCircuit.fit(Fuint 65)(zeros 65)=zeros 65.
Proof. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(size_zeros _). Qed.
Lemma or_zero_left_fit word:orB(zeros 65)(LoCircuit.LoCircuit.fit(Fuint 65)word)=LoCircuit.LoCircuit.fit(Fuint 65)word.
Proof. have Width:size(LoCircuit.LoCircuit.fit(Fuint 65)word)=65 by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Z:=or0B(LoCircuit.LoCircuit.fit(Fuint 65)word). rewrite Width in Z. exact Z. Qed.
Lemma or_zero_zero:orB(zeros 65)(zeros 65)=zeros 65.
Proof. have Z:=or0B(zeros 65). by rewrite size_zeros in Z. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem control_value op identifier bit:
 Store.acc 76045%num(ActualRegisterLane.lane_store view)=from_nat 7(mode op) ->
 List.In(identifier,bit)(fields op) -> Store.acc identifier(ActualRegisterLane.lane_store view)=[::bit].
Proof.
 move=>Function Member.
 have Frontiers:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)(frontier op).
 { constructor;last constructor. split;last exact Function.
   apply(DUTMULInputLookupFacts.type7 view). cbn[DUTMULInputLookupBindings.targets7 List.In];tauto. }
 have Equations:=DUTMULInputLookupFacts.actual_nodes view DUTMULInputLookupFacts.control_nodes DUTMULInputLookupFacts.control_tags DUTMULInputLookupFacts.control_included.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate op)Member.
 exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)Frontiers Equations Check)).
Qed.
Lemma source_width right:
 size(Store.acc(if right then 76046%num else 76047%num)(ActualRegisterLane.lane_store view))=64.
Proof.
 destruct right.
 - have Eq:=ActualRegisterLane.lane_reference_connection view 76046%num 75911%num 64 ltac:(apply MDUInputPortsBindings.pending;cbn[MDUInputPortsBindings.statements List.In];tauto)ltac:(apply(DUTMULInputLookupTypes.field_type view);cbn[DUTMULInputLookupTypes.typed_fields List.In];tauto).
   by rewrite Eq NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 - have Eq:=ActualRegisterLane.lane_reference_connection view 76047%num 75913%num 64 ltac:(apply MDUInputPortsBindings.pending;cbn[MDUInputPortsBindings.statements List.In];tauto)ltac:(apply(DUTMULInputLookupTypes.field_type view);cbn[DUTMULInputLookupTypes.typed_fields List.In];tauto).
   by rewrite Eq NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Lemma cat_sign sink signid source:
 TE.vtyp source(ActualFlatEdgeView.view_types view)=Fuint 64 ->
 size(Store.acc source(ActualRegisterLane.lane_store view))=64 ->
 List.In(@Snode VarOrder.T signid(@Eprim_unop VarOrder.T(Uextr 63 63)(@Eref VarOrder.T source)))DUTMULInputLookupBindings.statements ->
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T signid)(@Eref VarOrder.T source)))DUTMULInputLookupBindings.statements ->
 Store.acc sink(ActualRegisterLane.lane_store view)=sext 1(Store.acc source(ActualRegisterLane.lane_store view)).
Proof.
 move=>ST SW SignMember CatMember.
 have[BitType Bit]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ signid _(ActualFlatEdgeView.view_nodes view _ _(DUTMULInputLookupBindings.pending _ SignMember))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in BitType.
 change(Store.acc signid(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 63 63(Store.acc source(ActualRegisterLane.lane_store view))))in Bit.
 have SignWidth:size(extract 63 63(Store.acc source(ActualRegisterLane.lane_store view)))= 1 by rewrite size_extract.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 1 _ SignWidth)in Bit.
 have Sign:=extract_msb(Store.acc source(ActualRegisterLane.lane_store view)). rewrite SW in Sign.
 rewrite Sign in Bit.
 have[_ Cat]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ sink _(ActualFlatEdgeView.view_nodes view _ _(DUTMULInputLookupBindings.pending _ CatMember))Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Cat. cbn[LoFirrtl.type_of_fexpr]in Cat.
 rewrite ST BitType !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Cat.
 change(Store.acc sink(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(cat(Store.acc source(ActualRegisterLane.lane_store view))(Store.acc signid(ActualRegisterLane.lane_store view))))in Cat.
 rewrite Cat Bit. change(LoCircuit.LoCircuit.fit(Fuint 65)(sext 1(Store.acc source(ActualRegisterLane.lane_store view)))=sext 1(Store.acc source(ActualRegisterLane.lane_store view))).
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_sext SW.
Qed.
Lemma cat_unsigned sink source:
 TE.vtyp source(ActualFlatEdgeView.view_types view)=Fuint 64 ->
 size(Store.acc source(ActualRegisterLane.lane_store view))=64 ->
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bcat(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T source)))DUTMULInputLookupBindings.statements ->
 Store.acc sink(ActualRegisterLane.lane_store view)=zext 1(Store.acc source(ActualRegisterLane.lane_store view)).
Proof.
 move=>ST SW Member. rewrite(DUTMULInputLookup.cat_zero view sink source ST Member).
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_zext SW.
Qed.
Theorem actual_inputs op:
 Store.acc 76045%num(ActualRegisterLane.lane_store view)=from_nat 7(mode op) ->
 Store.acc 79615%num(ActualRegisterLane.lane_store view)=encode(left_signed op)(Store.acc 76047%num(ActualRegisterLane.lane_store view)) /\
 Store.acc 79613%num(ActualRegisterLane.lane_store view)=encode(right_signed op)(Store.acc 76046%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Function.
 have C44489:=control_value op 79704%num(flag op 0)Function ltac:(destruct op;cbn[fields List.In];tauto).
 have M44481:=DUTMULInputLookup.mux_literal view 79696%num 79704%num 79703%num(flag op 0)ltac:(wide)C44489 ltac:(member).
 have C44487:=control_value op 79702%num(flag op 1)Function ltac:(destruct op;cbn[fields List.In];tauto).
 have M44480:=DUTMULInputLookup.mux_literal view 79695%num 79702%num 79701%num(flag op 1)ltac:(wide)C44487 ltac:(member).
 have C44485:=control_value op 79700%num(flag op 2)Function ltac:(destruct op;cbn[fields List.In];tauto).
 have M44478:=DUTMULInputLookup.mux_literal view 79693%num 79700%num 79699%num(flag op 2)ltac:(wide)C44485 ltac:(member).
 have C44483:=control_value op 79698%num(flag op 3)Function ltac:(destruct op;cbn[fields List.In];tauto).
 have M44476:=DUTMULInputLookup.mux_literal view 79691%num 79698%num 79697%num(flag op 3)ltac:(wide)C44483 ltac:(member).
 have O44479:=DUTMULInputLookup.or_value view 79694%num 79696%num 79695%num ltac:(wide)ltac:(wide)ltac:(member).
 have O44477:=DUTMULInputLookup.or_value view 79692%num 79694%num 79693%num ltac:(wide)ltac:(wide)ltac:(member).
 have O44411:=DUTMULInputLookup.or_value view 79626%num 79692%num 79691%num ltac:(wide)ltac:(wide)ltac:(member).
 have Alias44399:=DUTMULInputLookup.reference view 79614%num 79626%num ltac:(wide)ltac:(member).
 have PT44400:=DUTMULInputLookupTypes.field_type view 79615%num(Fuint 65)ltac:(cbn[DUTMULInputLookupTypes.typed_fields List.In];tauto).
 have Port44400:=ActualRegisterLane.lane_reference_connection view 79615%num 79614%num 65 ltac:(apply DUTMULInputLookupBindings.pending;member)PT44400.
 have Selected41549:Store.acc 79615%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc(left_leaf op)(ActualRegisterLane.lane_store view)).
 { destruct op;rewrite Port44400 Alias44399 O44411 O44477 O44479 M44481 M44480 M44478 M44476;cbn[flag mode DUTMULHighResultFacts.tag left_leaf];rewrite ?or_zero_zero ?fit_zero ?or_zero_left_fit ?DUTMULInputLookup.or_zero_fit ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent;reflexivity. }
 have C44473:=control_value op 79688%num(flag op 0)Function ltac:(destruct op;cbn[fields List.In];tauto).
 have M44465:=DUTMULInputLookup.mux_literal view 79680%num 79688%num 79687%num(flag op 0)ltac:(wide)C44473 ltac:(member).
 have C44471:=control_value op 79686%num(flag op 1)Function ltac:(destruct op;cbn[fields List.In];tauto).
 have M44464:=DUTMULInputLookup.mux_literal view 79679%num 79686%num 79685%num(flag op 1)ltac:(wide)C44471 ltac:(member).
 have C44469:=control_value op 79684%num(flag op 2)Function ltac:(destruct op;cbn[fields List.In];tauto).
 have M44462:=DUTMULInputLookup.mux_literal view 79677%num 79684%num 79683%num(flag op 2)ltac:(wide)C44469 ltac:(member).
 have C44467:=control_value op 79682%num(flag op 3)Function ltac:(destruct op;cbn[fields List.In];tauto).
 have M44460:=DUTMULInputLookup.mux_literal view 79675%num 79682%num 79681%num(flag op 3)ltac:(wide)C44467 ltac:(member).
 have O44463:=DUTMULInputLookup.or_value view 79678%num 79680%num 79679%num ltac:(wide)ltac:(wide)ltac:(member).
 have O44461:=DUTMULInputLookup.or_value view 79676%num 79678%num 79677%num ltac:(wide)ltac:(wide)ltac:(member).
 have O44410:=DUTMULInputLookup.or_value view 79625%num 79676%num 79675%num ltac:(wide)ltac:(wide)ltac:(member).
 have Alias44397:=DUTMULInputLookup.reference view 79612%num 79625%num ltac:(wide)ltac:(member).
 have PT44398:=DUTMULInputLookupTypes.field_type view 79613%num(Fuint 65)ltac:(cbn[DUTMULInputLookupTypes.typed_fields List.In];tauto).
 have Port44398:=ActualRegisterLane.lane_reference_connection view 79613%num 79612%num 65 ltac:(apply DUTMULInputLookupBindings.pending;member)PT44398.
 have Selected41548:Store.acc 79613%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc(right_leaf op)(ActualRegisterLane.lane_store view)).
 { destruct op;rewrite Port44398 Alias44397 O44410 O44461 O44463 M44465 M44464 M44462 M44460;cbn[flag mode DUTMULHighResultFacts.tag right_leaf];rewrite ?or_zero_zero ?fit_zero ?or_zero_left_fit ?DUTMULInputLookup.or_zero_fit ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent;reflexivity. }
 have ST1:=DUTMULInputLookupTypes.field_type view 76047%num(Fuint 64)ltac:(cbn[DUTMULInputLookupTypes.typed_fields List.In];tauto).
 have ST2:=DUTMULInputLookupTypes.field_type view 76046%num(Fuint 64)ltac:(cbn[DUTMULInputLookupTypes.typed_fields List.In];tauto).
 have SW1:=source_width false. have SW2:=source_width true.
 have LS1:=cat_sign 79701%num 79707%num 76047%num ST1 SW1 ltac:(member)ltac:(member).
 have LS2:=cat_sign 79699%num 79706%num 76047%num ST1 SW1 ltac:(member)ltac:(member).
 have LZ3:=cat_unsigned 79697%num 76047%num ST1 SW1 ltac:(member).
 have RS1:=cat_sign 79685%num 79690%num 76046%num ST2 SW2 ltac:(member)ltac:(member).
 have RZ2:=cat_unsigned 79683%num 76046%num ST2 SW2 ltac:(member).
 have RZ3:=cat_unsigned 79681%num 76046%num ST2 SW2 ltac:(member).
 have Sized:forall b word,size word=64 ->size(encode b word)=65.
 { move=>b word W. rewrite /encode. destruct b;[by rewrite size_sext W|by rewrite size_zext W]. }
 destruct op;split;rewrite ?Selected41549 ?Selected41548 /left_leaf /right_leaf /left_signed /right_signed /encode ?LS1 ?LS2 ?LZ3 ?RS1 ?RZ2 ?RZ3;
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width;rewrite ?size_sext ?size_zext ?SW1 ?SW2;reflexivity.
Qed.
End Actual.
End DUTMULHighInputLookup.
Print Assumptions DUTMULHighInputLookup.actual_inputs.
Print Assumptions DUTMULInputLookup.actual_inputs.
