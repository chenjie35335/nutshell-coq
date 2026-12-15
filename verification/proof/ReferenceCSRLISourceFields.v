From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceRFStandardSourceLeaves ReferenceRFIndexedReadBindings ReferenceImmediateMuxSemantics ReferenceBitwiseImmediateI ReferenceRFBitwiseInstruction DUTRVCBitwiseFunctionBindings DUTRVCBitwiseReadIndices ReferenceBitwiseGuardExclusion ReferenceRFBitwiseData.
From NutProof Require CheckerRVCBitwiseReadAgreement ReferenceCAndiSources ReferenceCSRAISourceFields ReferenceRVCBitwiseSources ReferenceCSRLISelection ReferenceCSRLIGuardExclusion.
Module ReferenceCSRLISourceFields.
Definition targets3 : seq VarOrder.T := [::27544%num;27545%num;27546%num;27547%num;27516%num;27517%num;27515%num;27542%num;27543%num;23624%num;23659%num;24197%num;27101%num;27102%num;27103%num;27104%num;27105%num;27106%num;27107%num;27108%num;27109%num;27110%num;27111%num;27112%num;27113%num;27114%num;27115%num;27116%num;27505%num;27506%num;27507%num;27508%num;27509%num;27510%num;27511%num;27512%num;27513%num;27514%num;27524%num;27525%num;27526%num;27527%num;27528%num;27529%num;27530%num;27531%num;27532%num;27533%num;27534%num;27535%num;27536%num;27537%num;27538%num;27539%num;27540%num;27541%num].
Lemma types3 : check_type_targets targets3(Fuint 3)(propagate_node_types ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.source_type_nodes(frontier_type_table [::]))=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.source_type_nodes.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma type3 id : id \in targets3 -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3.
Proof.
 intro Member. apply(checked_type_targets_sound [::] ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.source_type_nodes targets3(Fuint 3)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - constructor.
 - apply(formal_node_equations_give_type_equations choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view) ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.source_type_nodes).
   apply List.Forall_forall. intros st InNodes.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.source_tags InNodes.
   have Actual:=ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.source_member st InNodes.
   destruct st;try discriminate Tag. apply(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply type_source_snode_pending. exact Actual.
 - exact types3.
 - exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member).
Qed.
Lemma mux3 position sink guard left right :
 reference_type_position_statement position=@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T left)(@Eref VarOrder.T right)) ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true -> left \in targets3 -> right \in targets3 ->
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 3)(if is_zero(Store.acc guard(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc right(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc left(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Same Valid L R.
 case Zero:(is_zero(Store.acc guard(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view position sink guard left right 3 3 Same Valid(type3 _ L)(type3 _ R)(erefl _)(erefl _)Zero).
 - exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view position sink guard left right 3 Same Valid(type3 _ L)(type3 _ R)Zero).
Qed.
Lemma selected_leaf : Store.acc 27547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27547%num 26171%num 9 7 (300,91)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26171%num 26172%num 9 0 (300,90)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26172%num 26173%num 12 0 (300,89)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26173%num 14936%num 15 0 (300,88)(erefl _)(erefl true)).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 10 _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 13 _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 16 _ (erefl true)).
 reflexivity. Qed.
Lemma base_field : is_zero(Store.acc 26061%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false -> Store.acc 27525%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. intro Active.
 have V27544:=mux3 (300,108) 27544%num 26061%num 27547%num 27546%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite Active selected_leaf (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27544.
 have V27542:=mux3 (300,109) 27542%num 25944%num 27545%num 27544%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite ReferenceCSRAISourceFields.ReferenceCSRAISourceFields.selected_leaf V27544 if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27542.
 have V27540:=mux3 (300,110) 27540%num 25830%num 27543%num 27542%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite ReferenceCAndiSources.ReferenceCAndiSources.selected_leaf V27542 if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27540.
 have V27538:=mux3 (300,111) 27538%num 25536%num 27541%num 27540%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.leaf_27541 V27540 if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27538.
 have V27536:=mux3 (300,112) 27536%num 25391%num 27539%num 27538%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.leaf_27539 V27538 if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27536.
 have V27534:=mux3 (300,113) 27534%num 25246%num 27537%num 27536%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.leaf_27537 V27536 if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27534.
 have V27532:=mux3 (300,114) 27532%num 25100%num 27535%num 27534%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.leaf_27535 V27534 if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27532.
 have V27530:=mux3 (300,115) 27530%num 24204%num 27533%num 27532%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.leaf_27533 V27532 if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27530.
 have V27528:=mux3 (300,116) 27528%num 23905%num 27531%num 27530%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.leaf_27531 V27530 if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27528.
 have V27526:=mux3 (300,117) 27526%num 23665%num 27529%num 27528%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.leaf_27529 V27528 if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27526.
 have V27525:=mux3 (300,118) 27525%num 23511%num 27527%num 27526%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.leaf_27527 V27526 if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27525.
 exact V27525. Qed.
Theorem actual_field : is_zero(Store.acc 26061%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false -> Store.acc 23659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. intro Active.
 have [Valid Normalize]:=ReferenceCSRLISelection.ReferenceCSRLISelection.active_instruction view Active.
 have L:=base_field Active.
 have E27524:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view (300,119)27524%num 27525%num 3(erefl _)(erefl true)(type3 27525%num(erefl true))Valid.
 have E24197:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view (300,120)24197%num 27524%num 3(erefl _)(erefl true)(type3 27524%num(erefl true)).
 have Left:Store.acc 24197%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite E24197 E27524 L Normalize !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _). reflexivity. }
 have Member:List.In ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24204 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows by do 37 right;left;reflexivity.
 have Bad:=ReferenceCSRLIGuardExclusion.ReferenceCSRLIGuardExclusion.compare_false tt _ view (erefl true)Member(erefl true)Active.
 have V27516:=mux3 (301,4) 27516%num 26061%num 24197%num 27517%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite Active Left (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27516.
 have V27515:=mux3 (301,5) 27515%num 25944%num 24197%num 27516%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite Left V27516 if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27515.
 have V27514:=mux3 (301,6) 27514%num 25830%num 24197%num 27515%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite Left V27515 if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27514.
 have V27513:=mux3 (301,7) 27513%num 25536%num 24197%num 27514%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Left V27514 if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27513.
 have V27512:=mux3 (301,8) 27512%num 25391%num 24197%num 27513%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Left V27513 if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27512.
 have V27511:=mux3 (301,9) 27511%num 25246%num 24197%num 27512%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Left V27512 if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27511.
 have V27509:=mux3 (301,10) 27509%num 25100%num 24197%num 27511%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Left V27511 if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27509.
 have V27508:=mux3 (301,11) 27508%num 24204%num 27510%num 27509%num(erefl _)(erefl true)(erefl true)(erefl true).
 change(Store.acc 24204%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Bad. have BadZero:is_zero(Store.acc 24204%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Bad. rewrite BadZero V27509 (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27508.
 have V27507:=mux3 (301,12) 27507%num 23665%num 24197%num 27508%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Left V27508 if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27507.
 have V27506:=mux3 (301,13) 27506%num 23511%num 24197%num 27507%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Left V27507 if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27506.
 have E27505:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view (301,14)27505%num 27506%num 3(erefl _)(erefl true)(type3 27506%num(erefl true))Valid.
 have E23659:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view (301,15)23659%num 27505%num 3(erefl _)(erefl true)(type3 27505%num(erefl true)).
 rewrite E23659 E27505 V27506 !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _). reflexivity. Qed.
Theorem actual_read_and_destination : is_zero(Store.acc 26061%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 26139%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))++[::true;false] /\
 Store.acc 26133%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))++[::true;false].
Proof. intro Active. have Field:=actual_field Active. split.
 exact(ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.port_cat view (312,60)26139%num 23659%num _ (erefl _)(erefl true)(erefl true)(size_extract 9 7 _)Field).
 exact(ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.port_cat view (312,59)26133%num 23659%num _ (erefl _)(erefl true)(erefl true)(size_extract 9 7 _)Field).
Qed.
Theorem actual_destination:is_zero(Store.acc 26061%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 26133%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7.
Proof. move=>Active. rewrite(CheckerRVCBitwiseReadAgreement.CheckerRVCBitwiseReadAgreement.prime_index _ 9 7 Logic.eq_refl). exact(proj2(actual_read_and_destination Active)). Qed.
Definition left_port:=nth(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ReadPort 0%num[::]0%num)ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports 8.
Theorem actual_left_read:is_zero(Store.acc 26061%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 26137%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc 26133%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. have Read:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read left_port view ltac:(unfold left_port,ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports;do 8 right;left;reflexivity).
 have[LI RD]:=actual_read_and_destination Active. rewrite LI RD in Read|-*. exact Read.
Qed.
End Actual.
Print Assumptions actual_read_and_destination.
End ReferenceCSRLISourceFields.
