From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualSelectedNodeEquations MisaReferenceWriteGateBindings ReferenceMscratchReadTypes ReferenceMscratchCSRRWISelectionBindings LoExpressionFacts TypeFlowCertificates UIntLiteralComparison ParameterizedRFTransitionCone.
Module MisaReferenceWriteGate.





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Theorem csrrwi_write_gate {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (15513%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 12 769 ->
 Store.acc (17309%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true].
Proof.
 move=> Address.
 pose te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view.
 pose store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.source_nodes NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.pending.
 have Get:=proj1 (List.Forall_forall _ _) Facts.
 have TypeEquations:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase [::] te store NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements Facts.
 have Empty:TypeFlowCertificates.frontier_type_facts te [::] by constructor.
 have Types:=TypeFlowCertificates.checked_type_targets_sound [::] NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets (Fuint 1) te Empty TypeEquations NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.cert_types.
 have T35577:=Types (35577%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 0 right;left;reflexivity).
 have T35579:=Types (35579%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 1 right;left;reflexivity).
 have T35581:=Types (35581%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 2 right;left;reflexivity).
 have T35583:=Types (35583%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 3 right;left;reflexivity).
 have T35585:=Types (35585%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 4 right;left;reflexivity).
 have T35587:=Types (35587%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 5 right;left;reflexivity).
 have T35589:=Types (35589%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 6 right;left;reflexivity).
 have T35591:=Types (35591%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 7 right;left;reflexivity).
 have T35593:=Types (35593%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 8 right;left;reflexivity).
 have T35595:=Types (35595%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 9 right;left;reflexivity).
 have T35597:=Types (35597%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 10 right;left;reflexivity).
 have T35599:=Types (35599%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 11 right;left;reflexivity).
 have T35601:=Types (35601%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 12 right;left;reflexivity).
 have T35603:=Types (35603%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 13 right;left;reflexivity).
 have T35605:=Types (35605%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 14 right;left;reflexivity).
 have T35607:=Types (35607%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 15 right;left;reflexivity).
 have T35609:=Types (35609%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 16 right;left;reflexivity).
 have T35611:=Types (35611%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 17 right;left;reflexivity).
 have T35613:=Types (35613%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 18 right;left;reflexivity).
 have T35615:=Types (35615%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 19 right;left;reflexivity).
 have T35617:=Types (35617%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 20 right;left;reflexivity).
 have T35619:=Types (35619%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 21 right;left;reflexivity).
 have T35621:=Types (35621%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 22 right;left;reflexivity).
 have T35623:=Types (35623%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 23 right;left;reflexivity).
 have T35625:=Types (35625%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 24 right;left;reflexivity).
 have T35627:=Types (35627%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 25 right;left;reflexivity).
 have T35629:=Types (35629%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 26 right;left;reflexivity).
 have T35631:=Types (35631%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 27 right;left;reflexivity).
 have T35633:=Types (35633%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 28 right;left;reflexivity).
 have T35635:=Types (35635%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 29 right;left;reflexivity).
 have T35637:=Types (35637%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 30 right;left;reflexivity).
 have T35639:=Types (35639%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 31 right;left;reflexivity).
 have T35641:=Types (35641%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 32 right;left;reflexivity).
 have T35642:=Types (35642%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 33 right;left;reflexivity).
 have T35640:=Types (35640%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 34 right;left;reflexivity).
 have T35638:=Types (35638%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 35 right;left;reflexivity).
 have T35636:=Types (35636%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 36 right;left;reflexivity).
 have T35634:=Types (35634%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 37 right;left;reflexivity).
 have T35632:=Types (35632%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 38 right;left;reflexivity).
 have T35630:=Types (35630%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 39 right;left;reflexivity).
 have T35628:=Types (35628%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 40 right;left;reflexivity).
 have T35626:=Types (35626%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 41 right;left;reflexivity).
 have T35624:=Types (35624%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 42 right;left;reflexivity).
 have T35622:=Types (35622%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 43 right;left;reflexivity).
 have T35620:=Types (35620%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 44 right;left;reflexivity).
 have T35618:=Types (35618%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 45 right;left;reflexivity).
 have T35616:=Types (35616%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 46 right;left;reflexivity).
 have T35614:=Types (35614%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 47 right;left;reflexivity).
 have T35612:=Types (35612%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 48 right;left;reflexivity).
 have T35610:=Types (35610%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 49 right;left;reflexivity).
 have T35608:=Types (35608%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 50 right;left;reflexivity).
 have T35606:=Types (35606%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 51 right;left;reflexivity).
 have T35604:=Types (35604%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 52 right;left;reflexivity).
 have T35602:=Types (35602%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 53 right;left;reflexivity).
 have T35600:=Types (35600%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 54 right;left;reflexivity).
 have T35598:=Types (35598%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 55 right;left;reflexivity).
 have T35596:=Types (35596%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 56 right;left;reflexivity).
 have T35594:=Types (35594%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 57 right;left;reflexivity).
 have T35592:=Types (35592%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 58 right;left;reflexivity).
 have T35590:=Types (35590%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 59 right;left;reflexivity).
 have T35588:=Types (35588%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 60 right;left;reflexivity).
 have T35586:=Types (35586%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 61 right;left;reflexivity).
 have T35584:=Types (35584%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 62 right;left;reflexivity).
 have T35582:=Types (35582%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 63 right;left;reflexivity).
 have T35580:=Types (35580%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 64 right;left;reflexivity).
 have T35578:=Types (35578%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 65 right;left;reflexivity).
 have T35576:=Types (35576%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 66 right;left;reflexivity).
 have T17309:=Types (17309%num) ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.targets;do 67 right;left;reflexivity).
 have T15513:=ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.typed12 view (15513%num) ltac:(unfold ReferenceMscratchReadTypes.ReferenceMscratchReadTypes.targets12;do 13 right;left;reflexivity).
 have Width:size (Store.acc (15513%num) store)= 12 by rewrite Address size_from_nat.
 have N35577:=Get lo_module_0_stmt_29375 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 0 right;left;reflexivity).
 have [Q35577 E35577]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35577%num) _ N35577 Logic.eq_refl.
 have N35579:=Get lo_module_0_stmt_29376 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 1 right;left;reflexivity).
 have [Q35579 E35579]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35579%num) _ N35579 Logic.eq_refl.
 have N35581:=Get lo_module_0_stmt_29377 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 2 right;left;reflexivity).
 have [Q35581 E35581]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35581%num) _ N35581 Logic.eq_refl.
 have N35583:=Get lo_module_0_stmt_29378 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 3 right;left;reflexivity).
 have [Q35583 E35583]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35583%num) _ N35583 Logic.eq_refl.
 have N35585:=Get lo_module_0_stmt_29379 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 4 right;left;reflexivity).
 have [Q35585 E35585]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35585%num) _ N35585 Logic.eq_refl.
 have N35587:=Get lo_module_0_stmt_29380 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 5 right;left;reflexivity).
 have [Q35587 E35587]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35587%num) _ N35587 Logic.eq_refl.
 have N35589:=Get lo_module_0_stmt_29381 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 6 right;left;reflexivity).
 have [Q35589 E35589]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35589%num) _ N35589 Logic.eq_refl.
 have N35591:=Get lo_module_0_stmt_29382 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 7 right;left;reflexivity).
 have [Q35591 E35591]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35591%num) _ N35591 Logic.eq_refl.
 have N35593:=Get lo_module_0_stmt_29383 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 8 right;left;reflexivity).
 have [Q35593 E35593]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35593%num) _ N35593 Logic.eq_refl.
 have N35595:=Get lo_module_0_stmt_29384 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 9 right;left;reflexivity).
 have [Q35595 E35595]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35595%num) _ N35595 Logic.eq_refl.
 have N35597:=Get lo_module_0_stmt_29385 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 10 right;left;reflexivity).
 have [Q35597 E35597]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35597%num) _ N35597 Logic.eq_refl.
 have N35599:=Get lo_module_0_stmt_29386 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 11 right;left;reflexivity).
 have [Q35599 E35599]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35599%num) _ N35599 Logic.eq_refl.
 have N35601:=Get lo_module_0_stmt_29387 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 12 right;left;reflexivity).
 have [Q35601 E35601]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35601%num) _ N35601 Logic.eq_refl.
 have N35603:=Get lo_module_0_stmt_29388 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 13 right;left;reflexivity).
 have [Q35603 E35603]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35603%num) _ N35603 Logic.eq_refl.
 have N35605:=Get lo_module_0_stmt_29389 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 14 right;left;reflexivity).
 have [Q35605 E35605]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35605%num) _ N35605 Logic.eq_refl.
 have N35607:=Get lo_module_0_stmt_29390 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 15 right;left;reflexivity).
 have [Q35607 E35607]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35607%num) _ N35607 Logic.eq_refl.
 have N35609:=Get lo_module_0_stmt_29391 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 16 right;left;reflexivity).
 have [Q35609 E35609]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35609%num) _ N35609 Logic.eq_refl.
 have N35611:=Get lo_module_0_stmt_29392 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 17 right;left;reflexivity).
 have [Q35611 E35611]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35611%num) _ N35611 Logic.eq_refl.
 have N35613:=Get lo_module_0_stmt_29393 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 18 right;left;reflexivity).
 have [Q35613 E35613]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35613%num) _ N35613 Logic.eq_refl.
 have N35615:=Get lo_module_0_stmt_29394 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 19 right;left;reflexivity).
 have [Q35615 E35615]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35615%num) _ N35615 Logic.eq_refl.
 have N35617:=Get lo_module_0_stmt_29395 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 20 right;left;reflexivity).
 have [Q35617 E35617]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35617%num) _ N35617 Logic.eq_refl.
 have N35619:=Get lo_module_0_stmt_29396 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 21 right;left;reflexivity).
 have [Q35619 E35619]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35619%num) _ N35619 Logic.eq_refl.
 have N35621:=Get lo_module_0_stmt_29397 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 22 right;left;reflexivity).
 have [Q35621 E35621]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35621%num) _ N35621 Logic.eq_refl.
 have N35623:=Get lo_module_0_stmt_29398 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 23 right;left;reflexivity).
 have [Q35623 E35623]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35623%num) _ N35623 Logic.eq_refl.
 have N35625:=Get lo_module_0_stmt_29399 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 24 right;left;reflexivity).
 have [Q35625 E35625]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35625%num) _ N35625 Logic.eq_refl.
 have N35627:=Get lo_module_0_stmt_29400 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 25 right;left;reflexivity).
 have [Q35627 E35627]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35627%num) _ N35627 Logic.eq_refl.
 have N35629:=Get lo_module_0_stmt_29401 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 26 right;left;reflexivity).
 have [Q35629 E35629]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35629%num) _ N35629 Logic.eq_refl.
 have N35631:=Get lo_module_0_stmt_29402 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 27 right;left;reflexivity).
 have [Q35631 E35631]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35631%num) _ N35631 Logic.eq_refl.
 have N35633:=Get lo_module_0_stmt_29403 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 28 right;left;reflexivity).
 have [Q35633 E35633]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35633%num) _ N35633 Logic.eq_refl.
 have N35635:=Get lo_module_0_stmt_29404 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 29 right;left;reflexivity).
 have [Q35635 E35635]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35635%num) _ N35635 Logic.eq_refl.
 have N35637:=Get lo_module_0_stmt_29405 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 30 right;left;reflexivity).
 have [Q35637 E35637]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35637%num) _ N35637 Logic.eq_refl.
 have N35639:=Get lo_module_0_stmt_29406 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 31 right;left;reflexivity).
 have [Q35639 E35639]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35639%num) _ N35639 Logic.eq_refl.
 have N35641:=Get lo_module_0_stmt_29407 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 32 right;left;reflexivity).
 have [Q35641 E35641]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35641%num) _ N35641 Logic.eq_refl.
 have N35642:=Get lo_module_0_stmt_29408 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 33 right;left;reflexivity).
 have [Q35642 E35642]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35642%num) _ N35642 Logic.eq_refl.
 have N35640:=Get lo_module_0_stmt_29409 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 34 right;left;reflexivity).
 have [Q35640 E35640]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35640%num) _ N35640 Logic.eq_refl.
 have N35638:=Get lo_module_0_stmt_29410 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 35 right;left;reflexivity).
 have [Q35638 E35638]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35638%num) _ N35638 Logic.eq_refl.
 have N35636:=Get lo_module_0_stmt_29411 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 36 right;left;reflexivity).
 have [Q35636 E35636]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35636%num) _ N35636 Logic.eq_refl.
 have N35634:=Get lo_module_0_stmt_29412 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 37 right;left;reflexivity).
 have [Q35634 E35634]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35634%num) _ N35634 Logic.eq_refl.
 have N35632:=Get lo_module_0_stmt_29413 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 38 right;left;reflexivity).
 have [Q35632 E35632]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35632%num) _ N35632 Logic.eq_refl.
 have N35630:=Get lo_module_0_stmt_29414 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 39 right;left;reflexivity).
 have [Q35630 E35630]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35630%num) _ N35630 Logic.eq_refl.
 have N35628:=Get lo_module_0_stmt_29415 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 40 right;left;reflexivity).
 have [Q35628 E35628]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35628%num) _ N35628 Logic.eq_refl.
 have N35626:=Get lo_module_0_stmt_29416 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 41 right;left;reflexivity).
 have [Q35626 E35626]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35626%num) _ N35626 Logic.eq_refl.
 have N35624:=Get lo_module_0_stmt_29417 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 42 right;left;reflexivity).
 have [Q35624 E35624]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35624%num) _ N35624 Logic.eq_refl.
 have N35622:=Get lo_module_0_stmt_29418 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 43 right;left;reflexivity).
 have [Q35622 E35622]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35622%num) _ N35622 Logic.eq_refl.
 have N35620:=Get lo_module_0_stmt_29419 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 44 right;left;reflexivity).
 have [Q35620 E35620]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35620%num) _ N35620 Logic.eq_refl.
 have N35618:=Get lo_module_0_stmt_29420 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 45 right;left;reflexivity).
 have [Q35618 E35618]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35618%num) _ N35618 Logic.eq_refl.
 have N35616:=Get lo_module_0_stmt_29421 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 46 right;left;reflexivity).
 have [Q35616 E35616]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35616%num) _ N35616 Logic.eq_refl.
 have N35614:=Get lo_module_0_stmt_29422 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 47 right;left;reflexivity).
 have [Q35614 E35614]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35614%num) _ N35614 Logic.eq_refl.
 have N35612:=Get lo_module_0_stmt_29423 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 48 right;left;reflexivity).
 have [Q35612 E35612]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35612%num) _ N35612 Logic.eq_refl.
 have N35610:=Get lo_module_0_stmt_29424 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 49 right;left;reflexivity).
 have [Q35610 E35610]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35610%num) _ N35610 Logic.eq_refl.
 have N35608:=Get lo_module_0_stmt_29425 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 50 right;left;reflexivity).
 have [Q35608 E35608]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35608%num) _ N35608 Logic.eq_refl.
 have N35606:=Get lo_module_0_stmt_29426 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 51 right;left;reflexivity).
 have [Q35606 E35606]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35606%num) _ N35606 Logic.eq_refl.
 have N35604:=Get lo_module_0_stmt_29427 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 52 right;left;reflexivity).
 have [Q35604 E35604]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35604%num) _ N35604 Logic.eq_refl.
 have N35602:=Get lo_module_0_stmt_29428 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 53 right;left;reflexivity).
 have [Q35602 E35602]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35602%num) _ N35602 Logic.eq_refl.
 have N35600:=Get lo_module_0_stmt_29429 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 54 right;left;reflexivity).
 have [Q35600 E35600]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35600%num) _ N35600 Logic.eq_refl.
 have N35598:=Get lo_module_0_stmt_29430 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 55 right;left;reflexivity).
 have [Q35598 E35598]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35598%num) _ N35598 Logic.eq_refl.
 have N35596:=Get lo_module_0_stmt_29431 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 56 right;left;reflexivity).
 have [Q35596 E35596]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35596%num) _ N35596 Logic.eq_refl.
 have N35594:=Get lo_module_0_stmt_29432 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 57 right;left;reflexivity).
 have [Q35594 E35594]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35594%num) _ N35594 Logic.eq_refl.
 have N35592:=Get lo_module_0_stmt_29433 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 58 right;left;reflexivity).
 have [Q35592 E35592]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35592%num) _ N35592 Logic.eq_refl.
 have N35590:=Get lo_module_0_stmt_29434 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 59 right;left;reflexivity).
 have [Q35590 E35590]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35590%num) _ N35590 Logic.eq_refl.
 have N35588:=Get lo_module_0_stmt_29435 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 60 right;left;reflexivity).
 have [Q35588 E35588]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35588%num) _ N35588 Logic.eq_refl.
 have N35586:=Get lo_module_0_stmt_29436 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 61 right;left;reflexivity).
 have [Q35586 E35586]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35586%num) _ N35586 Logic.eq_refl.
 have N35584:=Get lo_module_0_stmt_29437 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 62 right;left;reflexivity).
 have [Q35584 E35584]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35584%num) _ N35584 Logic.eq_refl.
 have N35582:=Get lo_module_0_stmt_29438 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 63 right;left;reflexivity).
 have [Q35582 E35582]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35582%num) _ N35582 Logic.eq_refl.
 have N35580:=Get lo_module_0_stmt_29439 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 64 right;left;reflexivity).
 have [Q35580 E35580]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35580%num) _ N35580 Logic.eq_refl.
 have N35578:=Get lo_module_0_stmt_29440 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 65 right;left;reflexivity).
 have [Q35578 E35578]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35578%num) _ N35578 Logic.eq_refl.
 have N35576:=Get lo_module_0_stmt_29441 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 66 right;left;reflexivity).
 have [Q35576 E35576]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35576%num) _ N35576 Logic.eq_refl.
 have N17309:=Get lo_module_0_stmt_29442 ltac:(unfold NutProof.MisaReferenceWriteGateBindings.MisaReferenceWriteGateBindings.statements;do 67 right;left;reflexivity).
 have [Q17309 E17309]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (17309%num) _ N17309 Logic.eq_refl.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::true;true;false;false;true;true;false;true;true;true;false;false] (from_nat 12 947) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35577.
 rewrite Address in E35577. change (Store.acc (35577%num) store=[::false]) in E35577.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::false;true;false;false;true;true;false;true;true;true;false;false] (from_nat 12 946) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35579.
 rewrite Address in E35579. change (Store.acc (35579%num) store=[::false]) in E35579.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::true;false;false;false;true;true;false;true;true;true;false;false] (from_nat 12 945) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35581.
 rewrite Address in E35581. change (Store.acc (35581%num) store=[::false]) in E35581.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::false;false;false;false;true;true;false;true;true;true;false;false] (from_nat 12 944) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35583.
 rewrite Address in E35583. change (Store.acc (35583%num) store=[::false]) in E35583.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::true;true;false;false;false;true;false;true;true;true;false;false] (from_nat 12 931) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35585.
 rewrite Address in E35585. change (Store.acc (35585%num) store=[::false]) in E35585.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::false;true;false;false;false;true;false;true;true;true;false;false] (from_nat 12 930) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35587.
 rewrite Address in E35587. change (Store.acc (35587%num) store=[::false]) in E35587.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::true;false;false;false;false;true;false;true;true;true;false;false] (from_nat 12 929) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35589.
 rewrite Address in E35589. change (Store.acc (35589%num) store=[::false]) in E35589.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::false;false;false;false;false;true;false;true;true;true;false;false] (from_nat 12 928) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35591.
 rewrite Address in E35591. change (Store.acc (35591%num) store=[::false]) in E35591.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::false;false;false;false;false;false;false;true;true;false;false;false] (from_nat 12 384) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35593.
 rewrite Address in E35593. change (Store.acc (35593%num) store=[::false]) in E35593.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::false;false;false;false;false;false;true;false;true;false;false;false] (from_nat 12 320) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35595.
 rewrite Address in E35595. change (Store.acc (35595%num) store=[::false]) in E35595.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::false;false;true;false;false;false;true;false;true;false;false;false] (from_nat 12 324) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35597.
 rewrite Address in E35597. change (Store.acc (35597%num) store=[::false]) in E35597.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::false;false;true;false;false;false;false;false;true;false;false;false] (from_nat 12 260) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35599.
 rewrite Address in E35599. change (Store.acc (35599%num) store=[::false]) in E35599.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::false;false;false;false;false;false;false;false;true;false;false;false] (from_nat 12 256) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35601.
 rewrite Address in E35601. change (Store.acc (35601%num) store=[::false]) in E35601.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::true;true;false;false;false;false;true;false;true;false;false;false] (from_nat 12 323) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35603.
 rewrite Address in E35603. change (Store.acc (35603%num) store=[::false]) in E35603.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::true;false;false;false;false;false;true;false;true;false;false;false] (from_nat 12 321) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35605.
 rewrite Address in E35605. change (Store.acc (35605%num) store=[::false]) in E35605.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::true;false;true;false;false;false;false;false;true;false;false;false] (from_nat 12 261) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35607.
 rewrite Address in E35607. change (Store.acc (35607%num) store=[::false]) in E35607.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::false;true;false;false;false;false;true;false;true;false;false;false] (from_nat 12 322) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35609.
 rewrite Address in E35609. change (Store.acc (35609%num) store=[::false]) in E35609.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::false;true;true;false;false;false;false;false;true;false;false;false] (from_nat 12 262) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35611.
 rewrite Address in E35611. change (Store.acc (35611%num) store=[::false]) in E35611.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::true;true;false;false;false;false;false;false;true;true;false;false] (from_nat 12 771) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35613.
 rewrite Address in E35613. change (Store.acc (35613%num) store=[::false]) in E35613.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::false;true;false;false;false;false;false;false;true;true;false;false] (from_nat 12 770) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35615.
 rewrite Address in E35615. change (Store.acc (35615%num) store=[::false]) in E35615.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::true;true;false;false;false;false;true;false;true;true;false;false] (from_nat 12 835) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35617.
 rewrite Address in E35617. change (Store.acc (35617%num) store=[::false]) in E35617.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::false;true;false;false;false;false;true;false;true;true;false;false] (from_nat 12 834) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35619.
 rewrite Address in E35619. change (Store.acc (35619%num) store=[::false]) in E35619.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::true;false;false;false;false;false;true;false;true;true;false;false] (from_nat 12 833) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35621.
 rewrite Address in E35621. change (Store.acc (35621%num) store=[::false]) in E35621.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::false;false;true;false;false;false;false;false;true;true;false;false] (from_nat 12 772) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35623.
 rewrite Address in E35623. change (Store.acc (35623%num) store=[::false]) in E35623.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::false;false;true;false;false;false;true;false;true;true;false;false] (from_nat 12 836) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35625.
 rewrite Address in E35625. change (Store.acc (35625%num) store=[::false]) in E35625.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::false;true;true;false;false;false;false;false;true;true;false;false] (from_nat 12 774) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35627.
 rewrite Address in E35627. change (Store.acc (35627%num) store=[::false]) in E35627.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::true;false;true;false;false;false;false;false;true;true;false;false] (from_nat 12 773) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35629.
 rewrite Address in E35629. change (Store.acc (35629%num) store=[::false]) in E35629.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::false;false;false;false;false;false;true;false;true;true;false;false] (from_nat 12 832) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35631.
 rewrite Address in E35631. change (Store.acc (35631%num) store=[::false]) in E35631.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::false;false;false;false;false;false;false;false;true;true;false;false] (from_nat 12 768) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35633.
 rewrite Address in E35633. change (Store.acc (35633%num) store=[::false]) in E35633.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::false;false;true;false;true;false;false;false;true;true;true;true] (from_nat 12 3860) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35635.
 rewrite Address in E35635. change (Store.acc (35635%num) store=[::false]) in E35635.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::true;true;false;false;true;false;false;false;true;true;true;true] (from_nat 12 3859) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35637.
 rewrite Address in E35637. change (Store.acc (35637%num) store=[::false]) in E35637.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::false;true;false;false;true;false;false;false;true;true;true;true] (from_nat 12 3858) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35639.
 rewrite Address in E35639. change (Store.acc (35639%num) store=[::false]) in E35639.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::true;false;false;false;true;false;false;false;true;true;true;true] (from_nat 12 3857) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35641.
 rewrite Address in E35641. change (Store.acc (35641%num) store=[::false]) in E35641.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (15513%num) 12 12 [::true;false;false;false;false;false;false;false;true;true;false;false] (from_nat 12 769) store te T15513 Width ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E35642.
 rewrite Address in E35642. change (Store.acc (35642%num) store=[::true]) in E35642.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35640.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35640.
 rewrite !zext0 E35642 in E35640.
 change (Store.acc (35640%num) store=[::true]) in E35640.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35638.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35638.
 rewrite T35640 in E35638.
 rewrite !zext0 E35641 in E35638.
 rewrite E35640 in E35638.
 change (Store.acc (35638%num) store=[::true]) in E35638.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35636.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35636.
 rewrite T35638 in E35636.
 rewrite !zext0 E35639 in E35636.
 rewrite E35638 in E35636.
 change (Store.acc (35636%num) store=[::true]) in E35636.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35634.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35634.
 rewrite T35636 in E35634.
 rewrite !zext0 E35637 in E35634.
 rewrite E35636 in E35634.
 change (Store.acc (35634%num) store=[::true]) in E35634.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35632.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35632.
 rewrite T35634 in E35632.
 rewrite !zext0 E35635 in E35632.
 rewrite E35634 in E35632.
 change (Store.acc (35632%num) store=[::true]) in E35632.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35630.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35630.
 rewrite T35632 in E35630.
 rewrite !zext0 E35633 in E35630.
 rewrite E35632 in E35630.
 change (Store.acc (35630%num) store=[::true]) in E35630.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35628.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35628.
 rewrite T35630 in E35628.
 rewrite !zext0 E35631 in E35628.
 rewrite E35630 in E35628.
 change (Store.acc (35628%num) store=[::true]) in E35628.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35626.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35626.
 rewrite T35628 in E35626.
 rewrite !zext0 E35629 in E35626.
 rewrite E35628 in E35626.
 change (Store.acc (35626%num) store=[::true]) in E35626.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35624.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35624.
 rewrite T35626 in E35624.
 rewrite !zext0 E35627 in E35624.
 rewrite E35626 in E35624.
 change (Store.acc (35624%num) store=[::true]) in E35624.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35622.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35622.
 rewrite T35624 in E35622.
 rewrite !zext0 E35625 in E35622.
 rewrite E35624 in E35622.
 change (Store.acc (35622%num) store=[::true]) in E35622.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35620.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35620.
 rewrite T35622 in E35620.
 rewrite !zext0 E35623 in E35620.
 rewrite E35622 in E35620.
 change (Store.acc (35620%num) store=[::true]) in E35620.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35618.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35618.
 rewrite T35620 in E35618.
 rewrite !zext0 E35621 in E35618.
 rewrite E35620 in E35618.
 change (Store.acc (35618%num) store=[::true]) in E35618.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35616.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35616.
 rewrite T35618 in E35616.
 rewrite !zext0 E35619 in E35616.
 rewrite E35618 in E35616.
 change (Store.acc (35616%num) store=[::true]) in E35616.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35614.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35614.
 rewrite T35616 in E35614.
 rewrite !zext0 E35617 in E35614.
 rewrite E35616 in E35614.
 change (Store.acc (35614%num) store=[::true]) in E35614.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35612.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35612.
 rewrite T35614 in E35612.
 rewrite !zext0 E35615 in E35612.
 rewrite E35614 in E35612.
 change (Store.acc (35612%num) store=[::true]) in E35612.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35610.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35610.
 rewrite T35612 in E35610.
 rewrite !zext0 E35613 in E35610.
 rewrite E35612 in E35610.
 change (Store.acc (35610%num) store=[::true]) in E35610.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35608.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35608.
 rewrite T35610 in E35608.
 rewrite !zext0 E35611 in E35608.
 rewrite E35610 in E35608.
 change (Store.acc (35608%num) store=[::true]) in E35608.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35606.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35606.
 rewrite T35608 in E35606.
 rewrite !zext0 E35609 in E35606.
 rewrite E35608 in E35606.
 change (Store.acc (35606%num) store=[::true]) in E35606.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35604.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35604.
 rewrite T35606 in E35604.
 rewrite !zext0 E35607 in E35604.
 rewrite E35606 in E35604.
 change (Store.acc (35604%num) store=[::true]) in E35604.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35602.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35602.
 rewrite T35604 in E35602.
 rewrite !zext0 E35605 in E35602.
 rewrite E35604 in E35602.
 change (Store.acc (35602%num) store=[::true]) in E35602.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35600.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35600.
 rewrite T35602 in E35600.
 rewrite !zext0 E35603 in E35600.
 rewrite E35602 in E35600.
 change (Store.acc (35600%num) store=[::true]) in E35600.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35598.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35598.
 rewrite T35600 in E35598.
 rewrite !zext0 E35601 in E35598.
 rewrite E35600 in E35598.
 change (Store.acc (35598%num) store=[::true]) in E35598.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35596.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35596.
 rewrite T35598 in E35596.
 rewrite !zext0 E35599 in E35596.
 rewrite E35598 in E35596.
 change (Store.acc (35596%num) store=[::true]) in E35596.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35594.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35594.
 rewrite T35596 in E35594.
 rewrite !zext0 E35597 in E35594.
 rewrite E35596 in E35594.
 change (Store.acc (35594%num) store=[::true]) in E35594.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35592.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35592.
 rewrite T35594 in E35592.
 rewrite !zext0 E35595 in E35592.
 rewrite E35594 in E35592.
 change (Store.acc (35592%num) store=[::true]) in E35592.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35590.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35590.
 rewrite T35592 in E35590.
 rewrite !zext0 E35593 in E35590.
 rewrite E35592 in E35590.
 change (Store.acc (35590%num) store=[::true]) in E35590.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35588.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35588.
 rewrite T35590 in E35588.
 rewrite !zext0 E35591 in E35588.
 rewrite E35590 in E35588.
 change (Store.acc (35588%num) store=[::true]) in E35588.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35586.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35586.
 rewrite T35588 in E35586.
 rewrite !zext0 E35589 in E35586.
 rewrite E35588 in E35586.
 change (Store.acc (35586%num) store=[::true]) in E35586.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35584.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35584.
 rewrite T35586 in E35584.
 rewrite !zext0 E35587 in E35584.
 rewrite E35586 in E35584.
 change (Store.acc (35584%num) store=[::true]) in E35584.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35582.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35582.
 rewrite T35584 in E35582.
 rewrite !zext0 E35585 in E35582.
 rewrite E35584 in E35582.
 change (Store.acc (35582%num) store=[::true]) in E35582.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35580.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35580.
 rewrite T35582 in E35580.
 rewrite !zext0 E35583 in E35580.
 rewrite E35582 in E35580.
 change (Store.acc (35580%num) store=[::true]) in E35580.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35578.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35578.
 rewrite T35580 in E35578.
 rewrite !zext0 E35581 in E35578.
 rewrite E35580 in E35578.
 change (Store.acc (35578%num) store=[::true]) in E35578.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35576.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35576.
 rewrite T35578 in E35576.
 rewrite !zext0 E35579 in E35576.
 rewrite E35578 in E35576.
 change (Store.acc (35576%num) store=[::true]) in E35576.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E17309.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17309.
 rewrite T35576 in E17309.
 rewrite !zext0 E35577 in E17309.
 rewrite E35576 in E17309.
 change (Store.acc (17309%num) store=[::true]) in E17309.
 exact E17309.
Qed.
Print Assumptions csrrwi_write_gate.

Theorem writable_address_gate {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (15513%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 12 769 ->
 Store.acc (17251%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true].
Proof.
 move=> Address. pose te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view
 ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.statements
 ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.source_nodes
 ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.pending.
 have Get:=proj1 (List.Forall_forall _ _) Facts.
 have N35645:=Get lo_module_0_stmt_29370 ltac:(unfold ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.statements;do 9 right;left;reflexivity).
 have [T35645 E35645]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35645%num) _ N35645 Logic.eq_refl.
 have N35644:=Get lo_module_0_stmt_29371 ltac:(unfold ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.statements;do 10 right;left;reflexivity).
 have [T35644 E35644]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35644%num) _ N35644 Logic.eq_refl.
 have N35643:=Get lo_module_0_stmt_29372 ltac:(unfold ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.statements;do 11 right;left;reflexivity).
 have [T35643 E35643]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35643%num) _ N35643 Logic.eq_refl.
 have N35573:=Get lo_module_0_stmt_29373 ltac:(unfold ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.statements;do 12 right;left;reflexivity).
 have [T35573 E35573]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35573%num) _ N35573 Logic.eq_refl.
 have N17251:=Get lo_module_0_stmt_29374 ltac:(unfold ReferenceMscratchCSRRWISelectionBindings.ReferenceMscratchCSRRWISelectionBindings.statements;do 13 right;left;reflexivity).
 have [T17251 E17251]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (17251%num) _ N17251 Logic.eq_refl.
 change (TE.vtyp (35645%num) te=Fuint 2) in T35645.
 change (TE.vtyp (35644%num) te=Fuint 1) in T35644.
 change (TE.vtyp (35643%num) te=Fuint 1) in T35643.
 change (Store.acc (35645%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 2) (extract 11 10 (Store.acc (15513%num) store))) in E35645.
 rewrite Address in E35645. change (Store.acc (35645%num) store=[::false;false]) in E35645.
 rewrite LoExpressionFacts.value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35644.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35644. rewrite T35645 E35645 in E35644.
 change (Store.acc (35644%num) store=[::false]) in E35644.
 change (Store.acc (35643%num) store=[::true]) in E35643.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T35573. rewrite T35644 T35643 in T35573.
 change (TE.vtyp (35573%num) te=Fuint 1) in T35573.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E35573.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35573. rewrite T35644 T35643 E35644 E35643 in E35573.
 change (Store.acc (35573%num) store=[::false]) in E35573.
 rewrite LoExpressionFacts.value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E17251.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17251. rewrite T35573 E35573 in E17251.
 change (Store.acc (17251%num) store=[::true]) in E17251. exact E17251.
Qed.
Theorem actual_gates {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (15513%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 12 769 ->
 Store.acc (17309%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true] /\
 Store.acc (17251%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true].
Proof. move=>Address. split; [exact (csrrwi_write_gate view Address)|exact (writable_address_gate view Address)]. Qed.
Print Assumptions writable_address_gate.
Print Assumptions actual_gates.
End MisaReferenceWriteGate.
