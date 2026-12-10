From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel FastLoSegments NutCoreSegmentCertificates ReferenceAddPathTypeMembers OriginalX0Assertion TypeFlowCertificates.
From NutProof Require ActualFlatEdgeView ActualRegisterLane X0TypeEnvironment X0ConnectionEquations ParameterizedRFTransitionCone ValueFlowCertificates MscratchWriteOwnerZero DUTMemoryZeroWriteOperandDecode DUTDecoderSourceFault.
Module InterruptPayloadScalarBindings.
Definition positions:seq nat:=[::10950;11671;11748;13357;15490;11670;11747;13356;15489;11669;11746;13355;15488;11668;11745;13354;15487;11667;11744;13353;15486;11666;11743;13352;15485;11665;11742;13351;15484;11664;11741;13350;15483;11663;11740;13349;15482;11662;11739;13348;15481;11661;11738;13347;15480;11660;11737;13346;15479;56508;22007;56507;22006;20087;56506;22005;20088;56505;22004;56504;22003;20085;56503;22002;20086;20089;56502;22001;56501;22000;20082;56500;21999;20083;56499;21998;56498;21997;20080;56497;21996;20081;20084;20090;20091;13479].
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_10950;lo_module_0_stmt_11671;lo_module_0_stmt_11748;lo_module_0_stmt_13357;lo_module_0_stmt_15490;lo_module_0_stmt_11670;lo_module_0_stmt_11747;lo_module_0_stmt_13356;lo_module_0_stmt_15489;lo_module_0_stmt_11669;lo_module_0_stmt_11746;lo_module_0_stmt_13355;lo_module_0_stmt_15488;lo_module_0_stmt_11668;lo_module_0_stmt_11745;lo_module_0_stmt_13354;lo_module_0_stmt_15487;lo_module_0_stmt_11667;lo_module_0_stmt_11744;lo_module_0_stmt_13353;lo_module_0_stmt_15486;lo_module_0_stmt_11666;lo_module_0_stmt_11743;lo_module_0_stmt_13352;lo_module_0_stmt_15485;lo_module_0_stmt_11665;lo_module_0_stmt_11742;lo_module_0_stmt_13351;lo_module_0_stmt_15484;lo_module_0_stmt_11664;lo_module_0_stmt_11741;lo_module_0_stmt_13350;lo_module_0_stmt_15483;lo_module_0_stmt_11663;lo_module_0_stmt_11740;lo_module_0_stmt_13349;lo_module_0_stmt_15482;lo_module_0_stmt_11662;lo_module_0_stmt_11739;lo_module_0_stmt_13348;lo_module_0_stmt_15481;lo_module_0_stmt_11661;lo_module_0_stmt_11738;lo_module_0_stmt_13347;lo_module_0_stmt_15480;lo_module_0_stmt_11660;lo_module_0_stmt_11737;lo_module_0_stmt_13346;lo_module_0_stmt_15479;lo_module_0_stmt_56508;lo_module_0_stmt_22007;lo_module_0_stmt_56507;lo_module_0_stmt_22006;lo_module_0_stmt_20087;lo_module_0_stmt_56506;lo_module_0_stmt_22005;lo_module_0_stmt_20088;lo_module_0_stmt_56505;lo_module_0_stmt_22004;lo_module_0_stmt_56504;lo_module_0_stmt_22003;lo_module_0_stmt_20085;lo_module_0_stmt_56503;lo_module_0_stmt_22002;lo_module_0_stmt_20086;lo_module_0_stmt_20089;lo_module_0_stmt_56502;lo_module_0_stmt_22001;lo_module_0_stmt_56501;lo_module_0_stmt_22000;lo_module_0_stmt_20082;lo_module_0_stmt_56500;lo_module_0_stmt_21999;lo_module_0_stmt_20083;lo_module_0_stmt_56499;lo_module_0_stmt_21998;lo_module_0_stmt_56498;lo_module_0_stmt_21997;lo_module_0_stmt_20080;lo_module_0_stmt_56497;lo_module_0_stmt_21996;lo_module_0_stmt_20081;lo_module_0_stmt_20084;lo_module_0_stmt_20090;lo_module_0_stmt_20091;lo_module_0_stmt_13479].
Definition source_at position:=nth(@Sskip VarOrder.T)(segment_source_table(Nat.div position 128))(Nat.modulo position 128).
Lemma rows:statements=map source_at positions.
Proof. vm_compute;reflexivity. Qed.
Lemma positions_valid:all(fun position=>(Nat.modulo position 128<size(segment_source_table(Nat.div position 128)))&&type_source_has_leaf(Nat.div position 128)segment_source_tree)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filters:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Definition declared_fields:seq(VarOrder.T*fgtyp):=[::(3355%num,Fuint 1);(3356%num,Fuint 1);(3357%num,Fuint 1);(3358%num,Fuint 1);(3359%num,Fuint 1);(3360%num,Fuint 1);(3361%num,Fuint 1);(3362%num,Fuint 1);(3363%num,Fuint 1);(3364%num,Fuint 1);(3365%num,Fuint 1);(3366%num,Fuint 1);(7612%num,Fuint 1);(7614%num,Fuint 1);(7616%num,Fuint 1);(7618%num,Fuint 1);(7620%num,Fuint 1);(7622%num,Fuint 1);(7624%num,Fuint 1);(7626%num,Fuint 1);(7628%num,Fuint 1);(7630%num,Fuint 1);(7632%num,Fuint 1);(7634%num,Fuint 1);(7975%num,Fuint 1);(7976%num,Fuint 1);(7977%num,Fuint 1);(7978%num,Fuint 1);(7979%num,Fuint 1);(7980%num,Fuint 1);(7981%num,Fuint 1);(7982%num,Fuint 1);(7983%num,Fuint 1);(7984%num,Fuint 1);(7985%num,Fuint 1);(7986%num,Fuint 1);(41502%num,Fuint 1);(41503%num,Fuint 1);(41504%num,Fuint 1);(41505%num,Fuint 1);(41506%num,Fuint 1);(41507%num,Fuint 1);(41508%num,Fuint 1);(41509%num,Fuint 1);(41510%num,Fuint 1);(41511%num,Fuint 1);(41512%num,Fuint 1);(41513%num,Fuint 1);(46677%num,Fuint 1);(46678%num,Fuint 1);(46679%num,Fuint 1);(46680%num,Fuint 1);(46681%num,Fuint 1);(46682%num,Fuint 1);(46683%num,Fuint 1);(46684%num,Fuint 1);(46685%num,Fuint 1);(46686%num,Fuint 1);(46687%num,Fuint 1);(46688%num,Fuint 1);(48349%num,Fuint 12);(48471%num,Fuint 1);(48472%num,Fuint 1);(48473%num,Fuint 1);(48474%num,Fuint 1);(48475%num,Fuint 1);(48476%num,Fuint 1);(48477%num,Fuint 1);(48478%num,Fuint 1);(48479%num,Fuint 1);(48480%num,Fuint 1);(48481%num,Fuint 1);(48482%num,Fuint 1)].
Lemma initial_types:all X0TypeEnvironment.X0TypeEnvironment.wire_initial_check declared_fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma frames:all(fun kv=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1)lo_module_0_stmts)declared_fields=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma statement_pending st:List.In st statements ->List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. apply List.filter_In. split.
 - rewrite rows in Member. apply List.in_map_iff in Member as[position[Same Member]]. subst st.
   have /andP[Bound Has]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
   rewrite <-segment_source_denote. apply(type_source_leaf_inclusion segment_source_table segment_source_tree(Nat.div position 128)Has). exact(type_source_nth_member(@Sskip VarOrder.T)_ _ Bound).
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filters Member).
Qed.
Lemma declared_type {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:List.In(id,typ)declared_fields ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member. have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ frames Member.
 cbn[X0TypeEnvironment.X0TypeEnvironment.wire_initial_check]in Initial. move/eqP:Initial=>Initial. exact(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view id typ Initial Outside).
Qed.
Lemma real_equation {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)sink body:List.In(@Snode VarOrder.T sink body)statements ->LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)sink body.
Proof. move=>Member. exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink body(statement_pending _ Member)). Qed.
Definition type_nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_10950;lo_module_0_stmt_11671;lo_module_0_stmt_11670;lo_module_0_stmt_11669;lo_module_0_stmt_11668;lo_module_0_stmt_11667;lo_module_0_stmt_11666;lo_module_0_stmt_11665;lo_module_0_stmt_11664;lo_module_0_stmt_11663;lo_module_0_stmt_11662;lo_module_0_stmt_11661;lo_module_0_stmt_11660].
Definition type_frontier:seq(VarOrder.T*fgtyp):=[::(48349%num,Fuint 12)].
Definition node_fields:seq(VarOrder.T*fgtyp):=[::(49966%num,Fuint 12);(49912%num,Fuint 1);(49913%num,Fuint 1);(49914%num,Fuint 1);(49915%num,Fuint 1);(49916%num,Fuint 1);(49917%num,Fuint 1);(49918%num,Fuint 1);(49919%num,Fuint 1);(49920%num,Fuint 1);(49921%num,Fuint 1);(49922%num,Fuint 1);(49923%num,Fuint 1)].
Lemma node_certificate:all(fun kv=>check_type_targets[::kv.1]kv.2(propagate_node_types type_nodes(frontier_type_table type_frontier)))node_fields=true.
Proof. vm_compute;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma type_frontiers:frontier_type_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)type_frontier.
Proof. constructor;[exact(declared_type view 48349%num(Fuint 12)ltac:(cbn[declared_fields List.In];tauto))|constructor]. Qed.
Lemma type_equations:List.Forall(type_node_equation(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))type_nodes.
Proof.
 apply(formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 unfold type_nodes.
 constructor;first exact(real_equation view 49966%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(real_equation view 49912%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(real_equation view 49913%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(real_equation view 49914%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(real_equation view 49915%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(real_equation view 49916%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(real_equation view 49917%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(real_equation view 49918%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(real_equation view 49919%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(real_equation view 49920%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(real_equation view 49921%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(real_equation view 49922%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(real_equation view 49923%num _ ltac:(cbn[statements List.In];tauto)).
 constructor.
Qed.
Local Opaque propagate_node_types frontier_type_table type_nodes type_frontier.
Lemma node_type id typ:List.In(id,typ)node_fields ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof. move=>Member. have Cert:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_certificate Member. exact(checked_type_targets_sound type_frontier type_nodes[::id]typ(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)type_frontiers type_equations Cert id(or_introl(erefl id))). Qed.
Lemma connection_as_node sink source width:
 List.In(@Sfcnct VarOrder.T sink(@Eref VarOrder.T source))statements ->
 TE.vtyp sink(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width ->TE.vtyp source(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)sink(@Eref VarOrder.T source).
Proof.
 move=>Member Sink Source. split;first by cbn[LoFirrtl.type_of_fexpr];rewrite Sink Source.
 exists(Store.acc source(ActualRegisterLane.ActualRegisterLane.lane_store view)). split.
 - rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(@Eref VarOrder.T source)choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody sink)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true)). by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
 - cbn[LoFirrtl.type_of_fexpr]. rewrite Source. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view sink source width(statement_pending _ Member)Sink).
Qed.
Ltac ft:=first[apply declared_type;cbn[declared_fields List.In];tauto|apply node_type;cbn[node_fields List.In];tauto].
Definition decoder_nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_10950;lo_module_0_stmt_11671;(@Snode VarOrder.T 48471%num (@Eref VarOrder.T (49912%num)));(@Snode VarOrder.T 46677%num (@Eref VarOrder.T (48471%num)));(@Snode VarOrder.T 3355%num (@Eref VarOrder.T (46677%num)));lo_module_0_stmt_11670;(@Snode VarOrder.T 48472%num (@Eref VarOrder.T (49913%num)));(@Snode VarOrder.T 46678%num (@Eref VarOrder.T (48472%num)));(@Snode VarOrder.T 3356%num (@Eref VarOrder.T (46678%num)));lo_module_0_stmt_11669;(@Snode VarOrder.T 48473%num (@Eref VarOrder.T (49914%num)));(@Snode VarOrder.T 46679%num (@Eref VarOrder.T (48473%num)));(@Snode VarOrder.T 3357%num (@Eref VarOrder.T (46679%num)));lo_module_0_stmt_11668;(@Snode VarOrder.T 48474%num (@Eref VarOrder.T (49915%num)));(@Snode VarOrder.T 46680%num (@Eref VarOrder.T (48474%num)));(@Snode VarOrder.T 3358%num (@Eref VarOrder.T (46680%num)));lo_module_0_stmt_11667;(@Snode VarOrder.T 48475%num (@Eref VarOrder.T (49916%num)));(@Snode VarOrder.T 46681%num (@Eref VarOrder.T (48475%num)));(@Snode VarOrder.T 3359%num (@Eref VarOrder.T (46681%num)));lo_module_0_stmt_11666;(@Snode VarOrder.T 48476%num (@Eref VarOrder.T (49917%num)));(@Snode VarOrder.T 46682%num (@Eref VarOrder.T (48476%num)));(@Snode VarOrder.T 3360%num (@Eref VarOrder.T (46682%num)));lo_module_0_stmt_11665;(@Snode VarOrder.T 48477%num (@Eref VarOrder.T (49918%num)));(@Snode VarOrder.T 46683%num (@Eref VarOrder.T (48477%num)));(@Snode VarOrder.T 3361%num (@Eref VarOrder.T (46683%num)));lo_module_0_stmt_11664;(@Snode VarOrder.T 48478%num (@Eref VarOrder.T (49919%num)));(@Snode VarOrder.T 46684%num (@Eref VarOrder.T (48478%num)));(@Snode VarOrder.T 3362%num (@Eref VarOrder.T (46684%num)));lo_module_0_stmt_11663;(@Snode VarOrder.T 48479%num (@Eref VarOrder.T (49920%num)));(@Snode VarOrder.T 46685%num (@Eref VarOrder.T (48479%num)));(@Snode VarOrder.T 3363%num (@Eref VarOrder.T (46685%num)));lo_module_0_stmt_11662;(@Snode VarOrder.T 48480%num (@Eref VarOrder.T (49921%num)));(@Snode VarOrder.T 46686%num (@Eref VarOrder.T (48480%num)));(@Snode VarOrder.T 3364%num (@Eref VarOrder.T (46686%num)));lo_module_0_stmt_11661;(@Snode VarOrder.T 48481%num (@Eref VarOrder.T (49922%num)));(@Snode VarOrder.T 46687%num (@Eref VarOrder.T (48481%num)));(@Snode VarOrder.T 3365%num (@Eref VarOrder.T (46687%num)));lo_module_0_stmt_11660;(@Snode VarOrder.T 48482%num (@Eref VarOrder.T (49923%num)));(@Snode VarOrder.T 46688%num (@Eref VarOrder.T (48482%num)));(@Snode VarOrder.T 3366%num (@Eref VarOrder.T (46688%num)))].
Lemma decoder_equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))decoder_nodes.
Proof. unfold decoder_nodes.
 constructor;first exact(real_equation view 49966%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(real_equation view 49912%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(connection_as_node 48471%num 49912%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 46677%num 48471%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 3355%num 46677%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(real_equation view 49913%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(connection_as_node 48472%num 49913%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 46678%num 48472%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 3356%num 46678%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(real_equation view 49914%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(connection_as_node 48473%num 49914%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 46679%num 48473%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 3357%num 46679%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(real_equation view 49915%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(connection_as_node 48474%num 49915%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 46680%num 48474%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 3358%num 46680%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(real_equation view 49916%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(connection_as_node 48475%num 49916%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 46681%num 48475%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 3359%num 46681%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(real_equation view 49917%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(connection_as_node 48476%num 49917%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 46682%num 48476%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 3360%num 46682%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(real_equation view 49918%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(connection_as_node 48477%num 49918%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 46683%num 48477%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 3361%num 46683%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(real_equation view 49919%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(connection_as_node 48478%num 49919%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 46684%num 48478%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 3362%num 46684%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(real_equation view 49920%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(connection_as_node 48479%num 49920%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 46685%num 48479%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 3363%num 46685%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(real_equation view 49921%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(connection_as_node 48480%num 49921%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 46686%num 48480%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 3364%num 46686%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(real_equation view 49922%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(connection_as_node 48481%num 49922%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 46687%num 48481%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 3365%num 46687%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(real_equation view 49923%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(connection_as_node 48482%num 49923%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 46688%num 48482%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 3366%num 46688%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor.
Qed.
Definition current_nodes:seq LoCircuit.LoCircuit.stmt:=[::(@Snode VarOrder.T 7975%num (@Eref VarOrder.T (7612%num)));(@Snode VarOrder.T 41502%num (@Eref VarOrder.T (7975%num)));(@Snode VarOrder.T 7976%num (@Eref VarOrder.T (7614%num)));(@Snode VarOrder.T 41503%num (@Eref VarOrder.T (7976%num)));lo_module_0_stmt_20087;(@Snode VarOrder.T 7977%num (@Eref VarOrder.T (7616%num)));(@Snode VarOrder.T 41504%num (@Eref VarOrder.T (7977%num)));lo_module_0_stmt_20088;(@Snode VarOrder.T 7978%num (@Eref VarOrder.T (7618%num)));(@Snode VarOrder.T 41505%num (@Eref VarOrder.T (7978%num)));(@Snode VarOrder.T 7979%num (@Eref VarOrder.T (7620%num)));(@Snode VarOrder.T 41506%num (@Eref VarOrder.T (7979%num)));lo_module_0_stmt_20085;(@Snode VarOrder.T 7980%num (@Eref VarOrder.T (7622%num)));(@Snode VarOrder.T 41507%num (@Eref VarOrder.T (7980%num)));lo_module_0_stmt_20086;lo_module_0_stmt_20089;(@Snode VarOrder.T 7981%num (@Eref VarOrder.T (7624%num)));(@Snode VarOrder.T 41508%num (@Eref VarOrder.T (7981%num)));(@Snode VarOrder.T 7982%num (@Eref VarOrder.T (7626%num)));(@Snode VarOrder.T 41509%num (@Eref VarOrder.T (7982%num)));lo_module_0_stmt_20082;(@Snode VarOrder.T 7983%num (@Eref VarOrder.T (7628%num)));(@Snode VarOrder.T 41510%num (@Eref VarOrder.T (7983%num)));lo_module_0_stmt_20083;(@Snode VarOrder.T 7984%num (@Eref VarOrder.T (7630%num)));(@Snode VarOrder.T 41511%num (@Eref VarOrder.T (7984%num)));(@Snode VarOrder.T 7985%num (@Eref VarOrder.T (7632%num)));(@Snode VarOrder.T 41512%num (@Eref VarOrder.T (7985%num)));lo_module_0_stmt_20080;(@Snode VarOrder.T 7986%num (@Eref VarOrder.T (7634%num)));(@Snode VarOrder.T 41513%num (@Eref VarOrder.T (7986%num)));lo_module_0_stmt_20081;lo_module_0_stmt_20084;lo_module_0_stmt_20090;lo_module_0_stmt_20091].
Lemma current_equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))current_nodes.
Proof. unfold current_nodes.
 constructor;first exact(connection_as_node 7975%num 7612%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 41502%num 7975%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 7976%num 7614%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 41503%num 7976%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(real_equation view 43332%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(connection_as_node 7977%num 7616%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 41504%num 7977%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(real_equation view 43331%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(connection_as_node 7978%num 7618%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 41505%num 7978%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 7979%num 7620%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 41506%num 7979%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(real_equation view 43333%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(connection_as_node 7980%num 7622%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 41507%num 7980%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(real_equation view 43330%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(real_equation view 43329%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(connection_as_node 7981%num 7624%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 41508%num 7981%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 7982%num 7626%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 41509%num 7982%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(real_equation view 43336%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(connection_as_node 7983%num 7628%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 41510%num 7983%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(real_equation view 43335%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(connection_as_node 7984%num 7630%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 41511%num 7984%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 7985%num 7632%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 41512%num 7985%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(real_equation view 43337%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(connection_as_node 7986%num 7634%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(connection_as_node 41513%num 7986%num 1 ltac:(cbn[statements List.In];tauto)ltac:(ft)ltac:(ft)).
 constructor;first exact(real_equation view 43334%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(real_equation view 43328%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(real_equation view 43327%num _ ltac:(cbn[statements List.In];tauto)).
 constructor;first exact(real_equation view 42657%num _ ltac:(cbn[statements List.In];tauto)).
 constructor.
Qed.
End Actual.
End InterruptPayloadScalarBindings.
