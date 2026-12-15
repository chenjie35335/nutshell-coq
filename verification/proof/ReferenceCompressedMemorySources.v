From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceRFStandardSourceLeaves ReferenceRFIndexedReadBindings ReferenceImmediateMuxSemantics ReferenceBitwiseImmediateI ReferenceRFBitwiseInstruction DUTRVCBitwiseFunctionBindings DUTRVCBitwiseReadIndices ReferenceBitwiseGuardExclusion ReferenceRFBitwiseData.
From NutProof Require ReferenceRVCBitwiseSources ReferenceCAndiInstruction ReferenceCAndiGuardExclusion CompressedMemoryDecodeSelection.
Module ReferenceCompressedMemorySources.
Definition targets3 : seq VarOrder.T := [::27544%num;27545%num;27546%num;27547%num;27548%num;27549%num;27550%num;27551%num;27552%num;27553%num;27554%num;27117%num;27515%num;27542%num;27543%num;23624%num;23659%num;24197%num;27101%num;27102%num;27103%num;27104%num;27105%num;27106%num;27107%num;27108%num;27109%num;27110%num;27111%num;27112%num;27113%num;27114%num;27115%num;27116%num;27505%num;27506%num;27507%num;27508%num;27509%num;27510%num;27511%num;27512%num;27513%num;27514%num;27524%num;27525%num;27526%num;27527%num;27528%num;27529%num;27530%num;27531%num;27532%num;27533%num;27534%num;27535%num;27536%num;27537%num;27538%num;27539%num;27540%num;27541%num].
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
Lemma leaf_27104:Store.acc 27104%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27104%num 23660%num 4 2(304,89) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23660%num 23661%num 4 0(304,88) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23661%num 27124%num 6 0(304,87) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27124%num 23662%num 9 0(300,55) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23662%num 14936%num 15 0(300,54) Logic.eq_refl Logic.eq_refl).
 rewrite /extract /high !size_low /low.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma leaf_27106:Store.acc 27106%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27106%num 23812%num 4 2(304,92) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23812%num 23813%num 4 0(304,91) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23813%num 27123%num 6 0(304,90) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27123%num 23814%num 9 0(300,58) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23814%num 14936%num 15 0(300,57) Logic.eq_refl Logic.eq_refl).
 rewrite /extract /high !size_low /low.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma leaf_27108:Store.acc 27108%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27108%num 24198%num 4 2(304,95) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 24198%num 24199%num 4 0(304,94) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 24199%num 27122%num 6 0(304,93) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27122%num 24200%num 9 0(300,62) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 24200%num 24201%num 12 0(300,61) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 24201%num 14936%num 15 0(300,60) Logic.eq_refl Logic.eq_refl).
 rewrite /extract /high !size_low /low.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma leaf_27110:Store.acc 27110%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27110%num 25241%num 4 2(304,98) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25241%num 25242%num 4 0(304,97) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25242%num 27121%num 6 0(304,96) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27121%num 25243%num 9 0(300,69) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25243%num 14936%num 15 0(300,68) Logic.eq_refl Logic.eq_refl).
 rewrite /extract /high !size_low /low.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma leaf_27112:Store.acc 27112%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27112%num 25386%num 4 2(304,101) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25386%num 25387%num 4 0(304,100) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25387%num 27120%num 6 0(304,99) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27120%num 25388%num 9 0(300,72) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25388%num 14936%num 15 0(300,71) Logic.eq_refl Logic.eq_refl).
 rewrite /extract /high !size_low /low.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma leaf_27114:Store.acc 27114%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27114%num 25531%num 4 2(304,104) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25531%num 25532%num 4 0(304,103) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25532%num 27119%num 6 0(304,102) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27119%num 25533%num 9 0(300,75) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25533%num 14936%num 15 0(300,74) Logic.eq_refl Logic.eq_refl).
 rewrite /extract /high !size_low /low.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma leaf_27116:Store.acc 27116%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27116%num 25674%num 4 2(304,107) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25674%num 25675%num 4 0(304,106) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25675%num 27118%num 6 0(304,105) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27118%num 25676%num 9 0(300,78) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25676%num 14936%num 15 0(300,77) Logic.eq_refl Logic.eq_refl).
 rewrite /extract /high !size_low /low.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma leaf_27117:Store.acc 27117%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27117%num 27160%num 4 2(304,49) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27160%num 27161%num 4 0(304,48) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27161%num 27162%num 6 0(304,46) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27162%num 27163%num 9 0(300,102) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27163%num 27164%num 12 0(300,101) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27164%num 14936%num 15 0(300,100) Logic.eq_refl Logic.eq_refl).
 rewrite /extract /high !size_low /low.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma leaf_27527:Store.acc 27527%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27527%num 27124%num 9 7(300,56) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27124%num 23662%num 9 0(300,55) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23662%num 14936%num 15 0(300,54) Logic.eq_refl Logic.eq_refl).
 rewrite /extract /high !size_low /low.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma leaf_27529:Store.acc 27529%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27529%num 27123%num 9 7(300,59) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27123%num 23814%num 9 0(300,58) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23814%num 14936%num 15 0(300,57) Logic.eq_refl Logic.eq_refl).
 rewrite /extract /high !size_low /low.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma leaf_27531:Store.acc 27531%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27531%num 27122%num 9 7(300,63) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27122%num 24200%num 9 0(300,62) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 24200%num 24201%num 12 0(300,61) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 24201%num 14936%num 15 0(300,60) Logic.eq_refl Logic.eq_refl).
 rewrite /extract /high !size_low /low.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma leaf_27533:Store.acc 27533%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27533%num 27523%num 9 7(300,67) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27523%num 24545%num 9 0(300,66) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 24545%num 24546%num 12 0(300,65) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 24546%num 14936%num 15 0(300,64) Logic.eq_refl Logic.eq_refl).
 rewrite /extract /high !size_low /low.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma leaf_27535:Store.acc 27535%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27535%num 27121%num 9 7(300,70) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27121%num 25243%num 9 0(300,69) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25243%num 14936%num 15 0(300,68) Logic.eq_refl Logic.eq_refl).
 rewrite /extract /high !size_low /low.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma leaf_27537:Store.acc 27537%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27537%num 27120%num 9 7(300,73) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27120%num 25388%num 9 0(300,72) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25388%num 14936%num 15 0(300,71) Logic.eq_refl Logic.eq_refl).
 rewrite /extract /high !size_low /low.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma leaf_27539:Store.acc 27539%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27539%num 27119%num 9 7(300,76) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27119%num 25533%num 9 0(300,75) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25533%num 14936%num 15 0(300,74) Logic.eq_refl Logic.eq_refl).
 rewrite /extract /high !size_low /low.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma leaf_27541:Store.acc 27541%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27541%num 27118%num 9 7(300,79) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27118%num 25676%num 9 0(300,78) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25676%num 14936%num 15 0(300,77) Logic.eq_refl Logic.eq_refl).
 rewrite /extract /high !size_low /low.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma leaf_27543:Store.acc 27543%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27543%num 25939%num 9 7(300,83) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25939%num 25940%num 9 0(300,82) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25940%num 25941%num 12 0(300,81) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25941%num 14936%num 15 0(300,80) Logic.eq_refl Logic.eq_refl).
 rewrite /extract /high !size_low /low.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma leaf_27545:Store.acc 27545%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27545%num 26056%num 9 7(300,87) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26056%num 26057%num 9 0(300,86) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26057%num 26058%num 12 0(300,85) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26058%num 14936%num 15 0(300,84) Logic.eq_refl Logic.eq_refl).
 rewrite /extract /high !size_low /low.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma leaf_27547:Store.acc 27547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27547%num 26171%num 9 7(300,91) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26171%num 26172%num 9 0(300,90) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26172%num 26173%num 12 0(300,89) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26173%num 14936%num 15 0(300,88) Logic.eq_refl Logic.eq_refl).
 rewrite /extract /high !size_low /low.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma leaf_27549:Store.acc 27549%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27549%num 26731%num 9 7(300,95) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26731%num 26732%num 9 0(300,94) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26732%num 26733%num 12 0(300,93) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26733%num 14936%num 15 0(300,92) Logic.eq_refl Logic.eq_refl).
 rewrite /extract /high !size_low /low.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma leaf_27551:Store.acc 27551%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27551%num 26785%num 9 7(300,99) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26785%num 26786%num 9 0(300,98) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26786%num 26787%num 12 0(300,97) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26787%num 14936%num 15 0(300,96) Logic.eq_refl Logic.eq_refl).
 rewrite /extract /high !size_low /low.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma leaf_27553:Store.acc 27553%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27553%num 27162%num 9 7(300,103) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27162%num 27163%num 9 0(300,102) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27163%num 27164%num 12 0(300,101) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27164%num 14936%num 15 0(300,100) Logic.eq_refl Logic.eq_refl).
 rewrite /extract /high !size_low /low.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma leaf_27554:Store.acc 27554%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27554%num 27557%num 9 7(300,48) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27557%num 27558%num 9 0(300,47) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27558%num 27559%num 12 0(300,45) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27559%num 14936%num 15 0(300,43) Logic.eq_refl Logic.eq_refl).
 rewrite /extract /high !size_low /low.
 generalize(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=>word.
 do 16(destruct word as[|? word];first reflexivity). reflexivity.
Qed.
Lemma base_CLW:is_zero(Store.acc 27167%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 27525%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Active.
 have E:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(300,104)27552%num _ Logic.eq_refl Logic.eq_refl.
 have[_ V27552]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V27552.
 cbn[LoFirrtl.type_of_fexpr]in V27552. rewrite(type3 27554%num Logic.eq_refl)in V27552.
 rewrite Active /= zext0 leaf_27554 maxnn size_extract subnn zext0 in V27552.
 have Size:size(extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=3:=size_extract _ _ _.
 rewrite -{1}Size take_size in V27552.
 have V27550:=mux3(300,105)27550%num 26844%num 27553%num 27552%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27553 V27552 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27550.
 have V27548:=mux3(300,106)27548%num 26736%num 27551%num 27550%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27551 V27550 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27548.
 have V27546:=mux3(300,107)27546%num 26682%num 27549%num 27548%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27549 V27548 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27546.
 have V27544:=mux3(300,108)27544%num 26061%num 27547%num 27546%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27547 V27546 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27544.
 have V27542:=mux3(300,109)27542%num 25944%num 27545%num 27544%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27545 V27544 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27542.
 have V27540:=mux3(300,110)27540%num 25830%num 27543%num 27542%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27543 V27542 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27540.
 have V27538:=mux3(300,111)27538%num 25536%num 27541%num 27540%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27541 V27540 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27538.
 have V27536:=mux3(300,112)27536%num 25391%num 27539%num 27538%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27539 V27538 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27536.
 have V27534:=mux3(300,113)27534%num 25246%num 27537%num 27536%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27537 V27536 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27534.
 have V27532:=mux3(300,114)27532%num 25100%num 27535%num 27534%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27535 V27534 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27532.
 have V27530:=mux3(300,115)27530%num 24204%num 27533%num 27532%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27533 V27532 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27530.
 have V27528:=mux3(300,116)27528%num 23905%num 27531%num 27530%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27531 V27530 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27528.
 have V27526:=mux3(300,117)27526%num 23665%num 27529%num 27528%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27529 V27528 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27526.
 have V27525:=mux3(300,118)27525%num 23511%num 27527%num 27526%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27527 V27526 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27525.
 exact V27525. Qed.
Theorem base_field_CLW:is_zero(Store.acc 27167%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 24197%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Active.
 have[Valid Decode]:=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.active_instruction view CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLW Active.
 have Base:=base_CLW Active.
 have Gate:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(300,119)27524%num 27525%num 3 Logic.eq_refl Logic.eq_refl(type3 27525%num Logic.eq_refl)Valid.
 have Alias:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(300,120)24197%num 27524%num 3 Logic.eq_refl Logic.eq_refl(type3 27524%num Logic.eq_refl).
 by rewrite Alias Gate Base Decode !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _).
Qed.
Lemma base_CLD:is_zero(Store.acc 24204%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 27525%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Active.
 have V27530:=mux3(300,115)27530%num 24204%num 27533%num 27532%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite Active leaf_27533(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27530.
 have V27528:=mux3(300,116)27528%num 23905%num 27531%num 27530%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27531 V27530 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27528.
 have V27526:=mux3(300,117)27526%num 23665%num 27529%num 27528%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27529 V27528 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27526.
 have V27525:=mux3(300,118)27525%num 23511%num 27527%num 27526%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27527 V27526 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27525.
 exact V27525. Qed.
Theorem base_field_CLD:is_zero(Store.acc 24204%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 24197%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Active.
 have[Valid Decode]:=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.active_instruction view CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLD Active.
 have Base:=base_CLD Active.
 have Gate:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(300,119)27524%num 27525%num 3 Logic.eq_refl Logic.eq_refl(type3 27525%num Logic.eq_refl)Valid.
 have Alias:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(300,120)24197%num 27524%num 3 Logic.eq_refl Logic.eq_refl(type3 27524%num Logic.eq_refl).
 by rewrite Alias Gate Base Decode !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _).
Qed.
Lemma base_CSW:is_zero(Store.acc 26844%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 27525%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Active.
 have V27550:=mux3(300,105)27550%num 26844%num 27553%num 27552%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite Active leaf_27553(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27550.
 have V27548:=mux3(300,106)27548%num 26736%num 27551%num 27550%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27551 V27550 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27548.
 have V27546:=mux3(300,107)27546%num 26682%num 27549%num 27548%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27549 V27548 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27546.
 have V27544:=mux3(300,108)27544%num 26061%num 27547%num 27546%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27547 V27546 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27544.
 have V27542:=mux3(300,109)27542%num 25944%num 27545%num 27544%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27545 V27544 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27542.
 have V27540:=mux3(300,110)27540%num 25830%num 27543%num 27542%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27543 V27542 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27540.
 have V27538:=mux3(300,111)27538%num 25536%num 27541%num 27540%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27541 V27540 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27538.
 have V27536:=mux3(300,112)27536%num 25391%num 27539%num 27538%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27539 V27538 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27536.
 have V27534:=mux3(300,113)27534%num 25246%num 27537%num 27536%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27537 V27536 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27534.
 have V27532:=mux3(300,114)27532%num 25100%num 27535%num 27534%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27535 V27534 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27532.
 have V27530:=mux3(300,115)27530%num 24204%num 27533%num 27532%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27533 V27532 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27530.
 have V27528:=mux3(300,116)27528%num 23905%num 27531%num 27530%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27531 V27530 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27528.
 have V27526:=mux3(300,117)27526%num 23665%num 27529%num 27528%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27529 V27528 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27526.
 have V27525:=mux3(300,118)27525%num 23511%num 27527%num 27526%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27527 V27526 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27525.
 exact V27525. Qed.
Theorem base_field_CSW:is_zero(Store.acc 26844%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 24197%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Active.
 have[Valid Decode]:=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.active_instruction view CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSW Active.
 have Base:=base_CSW Active.
 have Gate:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(300,119)27524%num 27525%num 3 Logic.eq_refl Logic.eq_refl(type3 27525%num Logic.eq_refl)Valid.
 have Alias:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(300,120)24197%num 27524%num 3 Logic.eq_refl Logic.eq_refl(type3 27524%num Logic.eq_refl).
 by rewrite Alias Gate Base Decode !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _).
Qed.
Lemma base_CSD:is_zero(Store.acc 23905%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 27525%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Active.
 have V27528:=mux3(300,116)27528%num 23905%num 27531%num 27530%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite Active leaf_27531(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27528.
 have V27526:=mux3(300,117)27526%num 23665%num 27529%num 27528%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27529 V27528 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27526.
 have V27525:=mux3(300,118)27525%num 23511%num 27527%num 27526%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27527 V27526 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27525.
 exact V27525. Qed.
Theorem base_field_CSD:is_zero(Store.acc 23905%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 24197%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Active.
 have[Valid Decode]:=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.active_instruction view CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSD Active.
 have Base:=base_CSD Active.
 have Gate:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(300,119)27524%num 27525%num 3 Logic.eq_refl Logic.eq_refl(type3 27525%num Logic.eq_refl)Valid.
 have Alias:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(300,120)24197%num 27524%num 3 Logic.eq_refl Logic.eq_refl(type3 27524%num Logic.eq_refl).
 by rewrite Alias Gate Base Decode !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _).
Qed.
Lemma data_CSW:is_zero(Store.acc 26844%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 27102%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Active.
 have E:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(304,108)27115%num _ Logic.eq_refl Logic.eq_refl.
 have[_ V27115]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V27115.
 cbn[LoFirrtl.type_of_fexpr]in V27115. rewrite(type3 27117%num Logic.eq_refl)in V27115.
 rewrite Active /= zext0 leaf_27117 maxnn size_extract subnn zext0 in V27115.
 have Size:size(extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=3:=size_extract _ _ _.
 rewrite -{1}Size take_size in V27115.
 have V27113:=mux3(304,109)27113%num 25536%num 27116%num 27115%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27116 V27115 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _)in V27113.
 have V27111:=mux3(304,110)27111%num 25391%num 27114%num 27113%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27114 V27113 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _)in V27111.
 have V27109:=mux3(304,111)27109%num 25246%num 27112%num 27111%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27112 V27111 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _)in V27109.
 have V27107:=mux3(304,112)27107%num 25100%num 27110%num 27109%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27110 V27109 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _)in V27107.
 have V27105:=mux3(304,113)27105%num 23905%num 27108%num 27107%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27108 V27107 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _)in V27105.
 have V27103:=mux3(304,114)27103%num 23665%num 27106%num 27105%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27106 V27105 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _)in V27103.
 have V27102:=mux3(304,115)27102%num 23511%num 27104%num 27103%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27104 V27103 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _)in V27102.
 exact V27102. Qed.
Theorem data_field_CSW:is_zero(Store.acc 26844%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 23624%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Active.
 have[Valid Decode]:=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.active_instruction view CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSW Active.
 have Base:=data_CSW Active.
 have Gate:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(304,116)27101%num 27102%num 3 Logic.eq_refl Logic.eq_refl(type3 27102%num Logic.eq_refl)Valid.
 have Alias:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(304,117)23624%num 27101%num 3 Logic.eq_refl Logic.eq_refl(type3 27101%num Logic.eq_refl).
 by rewrite Alias Gate Base Decode !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _).
Qed.
Lemma data_CSD:is_zero(Store.acc 23905%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 27102%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Active.
 have V27105:=mux3(304,113)27105%num 23905%num 27108%num 27107%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite Active leaf_27108(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _)in V27105.
 have V27103:=mux3(304,114)27103%num 23665%num 27106%num 27105%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27106 V27105 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _)in V27103.
 have V27102:=mux3(304,115)27102%num 23511%num 27104%num 27103%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite leaf_27104 V27103 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _)in V27102.
 exact V27102. Qed.
Theorem data_field_CSD:is_zero(Store.acc 23905%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 23624%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Active.
 have[Valid Decode]:=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.active_instruction view CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSD Active.
 have Base:=data_CSD Active.
 have Gate:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(304,116)27101%num 27102%num 3 Logic.eq_refl Logic.eq_refl(type3 27102%num Logic.eq_refl)Valid.
 have Alias:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(304,117)23624%num 27101%num 3 Logic.eq_refl Logic.eq_refl(type3 27101%num Logic.eq_refl).
 by rewrite Alias Gate Base Decode !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _).
Qed.
End Actual.
End ReferenceCompressedMemorySources.
