From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceRFStandardSourceLeaves ReferenceRFIndexedReadBindings ReferenceImmediateMuxSemantics ReferenceBitwiseImmediateI ReferenceRFBitwiseInstruction DUTRVCBitwiseFunctionBindings DUTRVCBitwiseReadIndices ReferenceBitwiseGuardExclusion ReferenceRFBitwiseData.
Module ReferenceRVCBitwiseSources.
Definition targets3 : seq VarOrder.T := [::23624%num;23659%num;24197%num;27101%num;27102%num;27103%num;27104%num;27105%num;27106%num;27107%num;27108%num;27109%num;27110%num;27111%num;27112%num;27113%num;27114%num;27115%num;27116%num;27505%num;27506%num;27507%num;27508%num;27509%num;27510%num;27511%num;27512%num;27513%num;27514%num;27524%num;27525%num;27526%num;27527%num;27528%num;27529%num;27530%num;27531%num;27532%num;27533%num;27534%num;27535%num;27536%num;27537%num;27538%num;27539%num;27540%num;27541%num].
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
Lemma leaf_27527 : Store.acc 27527%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27527%num 27124%num 9 7 (300,56)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27124%num 23662%num 9 0 (300,55)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23662%num 14936%num 15 0 (300,54)(erefl _)(erefl true)).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 (9+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 (15+1) _ (erefl true)).
 reflexivity.
Qed.
Lemma leaf_27529 : Store.acc 27529%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27529%num 27123%num 9 7 (300,59)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27123%num 23814%num 9 0 (300,58)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23814%num 14936%num 15 0 (300,57)(erefl _)(erefl true)).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 (9+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 (15+1) _ (erefl true)).
 reflexivity.
Qed.
Lemma leaf_27531 : Store.acc 27531%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27531%num 27122%num 9 7 (300,63)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27122%num 24200%num 9 0 (300,62)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 24200%num 24201%num 12 0 (300,61)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 24201%num 14936%num 15 0 (300,60)(erefl _)(erefl true)).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 (9+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 (12+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 (15+1) _ (erefl true)).
 reflexivity.
Qed.
Lemma leaf_27533 : Store.acc 27533%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27533%num 27523%num 9 7 (300,67)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27523%num 24545%num 9 0 (300,66)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 24545%num 24546%num 12 0 (300,65)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 24546%num 14936%num 15 0 (300,64)(erefl _)(erefl true)).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 (9+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 (12+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 (15+1) _ (erefl true)).
 reflexivity.
Qed.
Lemma leaf_27535 : Store.acc 27535%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27535%num 27121%num 9 7 (300,70)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27121%num 25243%num 9 0 (300,69)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25243%num 14936%num 15 0 (300,68)(erefl _)(erefl true)).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 (9+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 (15+1) _ (erefl true)).
 reflexivity.
Qed.
Lemma leaf_27537 : Store.acc 27537%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27537%num 27120%num 9 7 (300,73)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27120%num 25388%num 9 0 (300,72)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25388%num 14936%num 15 0 (300,71)(erefl _)(erefl true)).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 (9+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 (15+1) _ (erefl true)).
 reflexivity.
Qed.
Lemma leaf_27539 : Store.acc 27539%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27539%num 27119%num 9 7 (300,76)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27119%num 25533%num 9 0 (300,75)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25533%num 14936%num 15 0 (300,74)(erefl _)(erefl true)).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 (9+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 (15+1) _ (erefl true)).
 reflexivity.
Qed.
Lemma leaf_27541 : Store.acc 27541%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27541%num 27118%num 9 7 (300,79)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27118%num 25676%num 9 0 (300,78)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25676%num 14936%num 15 0 (300,77)(erefl _)(erefl true)).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 (9+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 (15+1) _ (erefl true)).
 reflexivity.
Qed.
Lemma leaf_27104 : Store.acc 27104%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27104%num 23660%num 4 2 (304,89)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23660%num 23661%num 4 0 (304,88)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23661%num 27124%num 6 0 (304,87)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27124%num 23662%num 9 0 (300,55)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23662%num 14936%num 15 0 (300,54)(erefl _)(erefl true)).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (4+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (6+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (9+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (15+1) _ (erefl true)).
 reflexivity.
Qed.
Lemma leaf_27106 : Store.acc 27106%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27106%num 23812%num 4 2 (304,92)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23812%num 23813%num 4 0 (304,91)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23813%num 27123%num 6 0 (304,90)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27123%num 23814%num 9 0 (300,58)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23814%num 14936%num 15 0 (300,57)(erefl _)(erefl true)).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (4+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (6+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (9+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (15+1) _ (erefl true)).
 reflexivity.
Qed.
Lemma leaf_27108 : Store.acc 27108%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27108%num 24198%num 4 2 (304,95)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 24198%num 24199%num 4 0 (304,94)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 24199%num 27122%num 6 0 (304,93)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27122%num 24200%num 9 0 (300,62)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 24200%num 24201%num 12 0 (300,61)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 24201%num 14936%num 15 0 (300,60)(erefl _)(erefl true)).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (4+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (6+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (9+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (12+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (15+1) _ (erefl true)).
 reflexivity.
Qed.
Lemma leaf_27110 : Store.acc 27110%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27110%num 25241%num 4 2 (304,98)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25241%num 25242%num 4 0 (304,97)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25242%num 27121%num 6 0 (304,96)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27121%num 25243%num 9 0 (300,69)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25243%num 14936%num 15 0 (300,68)(erefl _)(erefl true)).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (4+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (6+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (9+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (15+1) _ (erefl true)).
 reflexivity.
Qed.
Lemma leaf_27112 : Store.acc 27112%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27112%num 25386%num 4 2 (304,101)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25386%num 25387%num 4 0 (304,100)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25387%num 27120%num 6 0 (304,99)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27120%num 25388%num 9 0 (300,72)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25388%num 14936%num 15 0 (300,71)(erefl _)(erefl true)).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (4+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (6+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (9+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (15+1) _ (erefl true)).
 reflexivity.
Qed.
Lemma leaf_27114 : Store.acc 27114%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27114%num 25531%num 4 2 (304,104)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25531%num 25532%num 4 0 (304,103)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25532%num 27119%num 6 0 (304,102)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27119%num 25533%num 9 0 (300,75)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25533%num 14936%num 15 0 (300,74)(erefl _)(erefl true)).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (4+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (6+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (9+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (15+1) _ (erefl true)).
 reflexivity.
Qed.
Lemma leaf_27116 : Store.acc 27116%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27116%num 25674%num 4 2 (304,107)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25674%num 25675%num 4 0 (304,106)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25675%num 27118%num 6 0 (304,105)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27118%num 25676%num 9 0 (300,78)(erefl _)(erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 25676%num 14936%num 15 0 (300,77)(erefl _)(erefl true)).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (4+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (6+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (9+1) _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 (15+1) _ (erefl true)).
 reflexivity.
Qed.
Lemma chain_0_F6 : is_zero(Store.acc 25246%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false -> Store.acc 27525%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. intro Active.
 have V27534:=mux3 (300,113) 27534%num 25246%num 27537%num 27536%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27537 in V27534.
 rewrite Active (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27534.
 have V27532:=mux3 (300,114) 27532%num 25100%num 27535%num 27534%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27535 in V27532.
 rewrite V27534 in V27532. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27532.
 have V27530:=mux3 (300,115) 27530%num 24204%num 27533%num 27532%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27533 in V27530.
 rewrite V27532 in V27530. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27530.
 have V27528:=mux3 (300,116) 27528%num 23905%num 27531%num 27530%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27531 in V27528.
 rewrite V27530 in V27528. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27528.
 have V27526:=mux3 (300,117) 27526%num 23665%num 27529%num 27528%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27529 in V27526.
 rewrite V27528 in V27526. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27526.
 have V27525:=mux3 (300,118) 27525%num 23511%num 27527%num 27526%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27527 in V27525.
 rewrite V27526 in V27525. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27525.
 exact V27525.
Qed.
Lemma chain_0_F7 : is_zero(Store.acc 25391%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false -> Store.acc 27525%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. intro Active.
 have V27536:=mux3 (300,112) 27536%num 25391%num 27539%num 27538%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27539 in V27536.
 rewrite Active (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27536.
 have V27534:=mux3 (300,113) 27534%num 25246%num 27537%num 27536%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27537 in V27534.
 rewrite V27536 in V27534. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27534.
 have V27532:=mux3 (300,114) 27532%num 25100%num 27535%num 27534%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27535 in V27532.
 rewrite V27534 in V27532. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27532.
 have V27530:=mux3 (300,115) 27530%num 24204%num 27533%num 27532%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27533 in V27530.
 rewrite V27532 in V27530. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27530.
 have V27528:=mux3 (300,116) 27528%num 23905%num 27531%num 27530%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27531 in V27528.
 rewrite V27530 in V27528. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27528.
 have V27526:=mux3 (300,117) 27526%num 23665%num 27529%num 27528%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27529 in V27526.
 rewrite V27528 in V27526. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27526.
 have V27525:=mux3 (300,118) 27525%num 23511%num 27527%num 27526%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27527 in V27525.
 rewrite V27526 in V27525. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27525.
 exact V27525.
Qed.
Lemma chain_0_F8 : is_zero(Store.acc 25536%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false -> Store.acc 27525%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. intro Active.
 have V27538:=mux3 (300,111) 27538%num 25536%num 27541%num 27540%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27541 in V27538.
 rewrite Active (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27538.
 have V27536:=mux3 (300,112) 27536%num 25391%num 27539%num 27538%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27539 in V27536.
 rewrite V27538 in V27536. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27536.
 have V27534:=mux3 (300,113) 27534%num 25246%num 27537%num 27536%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27537 in V27534.
 rewrite V27536 in V27534. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27534.
 have V27532:=mux3 (300,114) 27532%num 25100%num 27535%num 27534%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27535 in V27532.
 rewrite V27534 in V27532. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27532.
 have V27530:=mux3 (300,115) 27530%num 24204%num 27533%num 27532%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27533 in V27530.
 rewrite V27532 in V27530. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27530.
 have V27528:=mux3 (300,116) 27528%num 23905%num 27531%num 27530%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27531 in V27528.
 rewrite V27530 in V27528. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27528.
 have V27526:=mux3 (300,117) 27526%num 23665%num 27529%num 27528%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27529 in V27526.
 rewrite V27528 in V27526. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27526.
 have V27525:=mux3 (300,118) 27525%num 23511%num 27527%num 27526%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27527 in V27525.
 rewrite V27526 in V27525. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) in V27525.
 exact V27525.
Qed.
Lemma chain_1_F6 : is_zero(Store.acc 25246%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false -> Store.acc 27102%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. intro Active.
 have V27109:=mux3 (304,111) 27109%num 25246%num 27112%num 27111%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27112 in V27109.
 rewrite Active (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _) in V27109.
 have V27107:=mux3 (304,112) 27107%num 25100%num 27110%num 27109%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27110 in V27107.
 rewrite V27109 in V27107. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _) in V27107.
 have V27105:=mux3 (304,113) 27105%num 23905%num 27108%num 27107%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27108 in V27105.
 rewrite V27107 in V27105. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _) in V27105.
 have V27103:=mux3 (304,114) 27103%num 23665%num 27106%num 27105%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27106 in V27103.
 rewrite V27105 in V27103. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _) in V27103.
 have V27102:=mux3 (304,115) 27102%num 23511%num 27104%num 27103%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27104 in V27102.
 rewrite V27103 in V27102. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _) in V27102.
 exact V27102.
Qed.
Lemma chain_1_F7 : is_zero(Store.acc 25391%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false -> Store.acc 27102%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. intro Active.
 have V27111:=mux3 (304,110) 27111%num 25391%num 27114%num 27113%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27114 in V27111.
 rewrite Active (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _) in V27111.
 have V27109:=mux3 (304,111) 27109%num 25246%num 27112%num 27111%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27112 in V27109.
 rewrite V27111 in V27109. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _) in V27109.
 have V27107:=mux3 (304,112) 27107%num 25100%num 27110%num 27109%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27110 in V27107.
 rewrite V27109 in V27107. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _) in V27107.
 have V27105:=mux3 (304,113) 27105%num 23905%num 27108%num 27107%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27108 in V27105.
 rewrite V27107 in V27105. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _) in V27105.
 have V27103:=mux3 (304,114) 27103%num 23665%num 27106%num 27105%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27106 in V27103.
 rewrite V27105 in V27103. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _) in V27103.
 have V27102:=mux3 (304,115) 27102%num 23511%num 27104%num 27103%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27104 in V27102.
 rewrite V27103 in V27102. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _) in V27102.
 exact V27102.
Qed.
Lemma chain_1_F8 : is_zero(Store.acc 25536%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false -> Store.acc 27102%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. intro Active.
 have V27113:=mux3 (304,109) 27113%num 25536%num 27116%num 27115%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27116 in V27113.
 rewrite Active (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _) in V27113.
 have V27111:=mux3 (304,110) 27111%num 25391%num 27114%num 27113%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27114 in V27111.
 rewrite V27113 in V27111. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _) in V27111.
 have V27109:=mux3 (304,111) 27109%num 25246%num 27112%num 27111%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27112 in V27109.
 rewrite V27111 in V27109. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _) in V27109.
 have V27107:=mux3 (304,112) 27107%num 25100%num 27110%num 27109%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27110 in V27107.
 rewrite V27109 in V27107. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _) in V27107.
 have V27105:=mux3 (304,113) 27105%num 23905%num 27108%num 27107%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27108 in V27105.
 rewrite V27107 in V27105. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _) in V27105.
 have V27103:=mux3 (304,114) 27103%num 23665%num 27106%num 27105%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27106 in V27103.
 rewrite V27105 in V27103. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _) in V27103.
 have V27102:=mux3 (304,115) 27102%num 23511%num 27104%num 27103%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite leaf_27104 in V27102.
 rewrite V27103 in V27102. rewrite if_same (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _) in V27102.
 exact V27102.
Qed.
Lemma base_fields f : DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 24197%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 23624%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Supported Active.
 have[Valid[_ Normalize]]:=ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.active_instruction f view Active.
 have L:Store.acc 27525%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { destruct f;try discriminate Supported;[exact(chain_0_F6 Active)|exact(chain_0_F7 Active)|exact(chain_0_F8 Active)]. }
 have R:Store.acc 27102%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { destruct f;try discriminate Supported;[exact(chain_1_F6 Active)|exact(chain_1_F7 Active)|exact(chain_1_F8 Active)]. }
 have E27524:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view (300,119)27524%num 27525%num 3(erefl _)(erefl true)(type3 27525%num (erefl true))Valid.
 have E27101:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view (304,116)27101%num 27102%num 3(erefl _)(erefl true)(type3 27102%num (erefl true))Valid.
 have E24197:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view (300,120)24197%num 27524%num 3(erefl _)(erefl true)(type3 27524%num (erefl true)).
 have E23624:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view (304,117)23624%num 27101%num 3(erefl _)(erefl true)(type3 27101%num (erefl true)).
 split.
 - rewrite E24197 E27524 L Normalize (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 32 _ (erefl true)) (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _) (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _). reflexivity.
 - rewrite E23624 E27101 R Normalize (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 32 _ (erefl true)) (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _) (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _). reflexivity.
Qed.
Lemma not_24204 f : DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 24204%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 intros Supported Active.
 have Member:List.In ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24204 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows by do 37 right;left;reflexivity.
 have Selected:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern _ view (ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.ordinary_member f) ltac:(by rewrite ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_identity).
 case Zero:(is_zero(Store.acc 24204%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 have Other:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern _ view Member Zero.
 have[Width1 _]:=proj1(List.Forall_forall _ _)ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.padded _ (ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.ordinary_member f).
 have[Width2 _]:=proj1(List.Forall_forall _ _)ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.padded _ Member.
 have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32 (low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) _ _ (size_low _ _) Width1 Width2.
 rewrite Selected Other in Cross.
 have Different:andB(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row f))(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24204) != andB(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24204)(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row f)).
 { destruct f;vm_compute in Supported|-*;try discriminate Supported;reflexivity. }
 by rewrite Cross eqxx in Different.
Qed.
Lemma outer_F6 word : size word=3 -> Store.acc 24197%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=word -> is_zero(Store.acc 24204%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true -> is_zero(Store.acc 25246%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false -> Store.acc 27506%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=word.
Proof. intros Width Base Bad Active.
 have V27511:=mux3 (301,9) 27511%num 25246%num 24197%num 27512%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Base Active (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 word Width) in V27511.
 have V27509:=mux3 (301,10) 27509%num 25100%num 24197%num 27511%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Base V27511 if_same (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 word Width) in V27509.
 have V27508:=mux3 (301,11) 27508%num 24204%num 27510%num 27509%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Bad V27509 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 word Width) in V27508.
 have V27507:=mux3 (301,12) 27507%num 23665%num 24197%num 27508%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Base V27508 if_same (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 word Width) in V27507.
 have V27506:=mux3 (301,13) 27506%num 23511%num 24197%num 27507%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Base V27507 if_same (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 word Width) in V27506.
 exact V27506.
Qed.
Lemma outer_F7 word : size word=3 -> Store.acc 24197%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=word -> is_zero(Store.acc 24204%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true -> is_zero(Store.acc 25391%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false -> Store.acc 27506%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=word.
Proof. intros Width Base Bad Active.
 have V27512:=mux3 (301,8) 27512%num 25391%num 24197%num 27513%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Base Active (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 word Width) in V27512.
 have V27511:=mux3 (301,9) 27511%num 25246%num 24197%num 27512%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Base V27512 if_same (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 word Width) in V27511.
 have V27509:=mux3 (301,10) 27509%num 25100%num 24197%num 27511%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Base V27511 if_same (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 word Width) in V27509.
 have V27508:=mux3 (301,11) 27508%num 24204%num 27510%num 27509%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Bad V27509 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 word Width) in V27508.
 have V27507:=mux3 (301,12) 27507%num 23665%num 24197%num 27508%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Base V27508 if_same (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 word Width) in V27507.
 have V27506:=mux3 (301,13) 27506%num 23511%num 24197%num 27507%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Base V27507 if_same (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 word Width) in V27506.
 exact V27506.
Qed.
Lemma outer_F8 word : size word=3 -> Store.acc 24197%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=word -> is_zero(Store.acc 24204%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true -> is_zero(Store.acc 25536%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false -> Store.acc 27506%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=word.
Proof. intros Width Base Bad Active.
 have V27513:=mux3 (301,7) 27513%num 25536%num 24197%num 27514%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Base Active (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 word Width) in V27513.
 have V27512:=mux3 (301,8) 27512%num 25391%num 24197%num 27513%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Base V27513 if_same (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 word Width) in V27512.
 have V27511:=mux3 (301,9) 27511%num 25246%num 24197%num 27512%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Base V27512 if_same (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 word Width) in V27511.
 have V27509:=mux3 (301,10) 27509%num 25100%num 24197%num 27511%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Base V27511 if_same (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 word Width) in V27509.
 have V27508:=mux3 (301,11) 27508%num 24204%num 27510%num 27509%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Bad V27509 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 word Width) in V27508.
 have V27507:=mux3 (301,12) 27507%num 23665%num 24197%num 27508%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Base V27508 if_same (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 word Width) in V27507.
 have V27506:=mux3 (301,13) 27506%num 23511%num 24197%num 27507%num(erefl _)(erefl true)(erefl true)(erefl true).
 rewrite Base V27507 if_same (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 word Width) in V27506.
 exact V27506.
Qed.
Theorem actual_fields f : DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 23659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 23624%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Supported Active. have[Left Right]:=base_fields f Supported Active.
 have Bad:=not_24204 f Supported Active.
 have[Valid _]:=ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.active_instruction f view Active.
 have Outer:Store.acc 27506%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { destruct f;try discriminate Supported;
 [exact(outer_F6 _ (size_extract 9 7 _)Left Bad Active)|exact(outer_F7 _ (size_extract 9 7 _)Left Bad Active)|exact(outer_F8 _ (size_extract 9 7 _)Left Bad Active)]. }
 have E27505:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view (301,14)27505%num 27506%num 3(erefl _)(erefl true)(type3 27506%num (erefl true))Valid.
 have E23659:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view (301,15)23659%num 27505%num 3(erefl _)(erefl true)(type3 27505%num (erefl true)).
 split;last exact Right.
 rewrite E23659 E27505 Outer !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _). reflexivity.
Qed.
Lemma port_cat position sink source word :
 reference_type_position_statement position=@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bcat(@Econst VarOrder.T(Fuint 2)[::true;false])(@Eref VarOrder.T source)) ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->source \in targets3 ->size word=3 ->Store.acc source(ActualRegisterLane.ActualRegisterLane.lane_store view)=word ->
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=word++[::true;false].
Proof.
 intros Same Valid Member Width Word.
 have Eq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view position sink _ Same Valid.
 have[_ Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view) sink (@Econst VarOrder.T(Fuint 2)[::true;false])(@Eref VarOrder.T source)2 3 [::true;false] word (erefl true)(erefl true)(erefl _)(type3 source Member)(erefl _)ltac:(by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Word)(erefl _)Width Eq.
 exact Value.
Qed.
Theorem actual_read_sources f : DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.read_source(ReferenceRFBitwiseData.ReferenceRFBitwiseData.left_port f))(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))++[::true;false] /\
 Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.read_source(ReferenceRFBitwiseData.ReferenceRFBitwiseData.right_port f))(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))++[::true;false].
Proof.
 intros Supported Active. have[Left Right]:=actual_fields f Supported Active.
 destruct f;try discriminate Supported;split.
 - exact(port_cat (318,51) 25355%num 23659%num _ (erefl _)(erefl true)(erefl true)(size_extract 9 7 _)Left).
 - exact(port_cat (318,52) 25323%num 23624%num _ (erefl _)(erefl true)(erefl true)(size_extract 4 2 _)Right).
 - exact(port_cat (317,38) 25500%num 23659%num _ (erefl _)(erefl true)(erefl true)(size_extract 9 7 _)Left).
 - exact(port_cat (317,39) 25468%num 23624%num _ (erefl _)(erefl true)(erefl true)(size_extract 4 2 _)Right).
 - exact(port_cat (316,25) 25643%num 23659%num _ (erefl _)(erefl true)(erefl true)(size_extract 9 7 _)Left).
 - exact(port_cat (316,26) 25611%num 23624%num _ (erefl _)(erefl true)(erefl true)(size_extract 4 2 _)Right).
Qed.
End Actual.
Print Assumptions actual_read_sources.
Print Assumptions chain_1_F8.
End ReferenceRVCBitwiseSources.
