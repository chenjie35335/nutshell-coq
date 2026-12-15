From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceRFStandardSourceLeaves ReferenceRFIndexedReadBindings ReferenceImmediateMuxSemantics ReferenceBitwiseImmediateI ReferenceRFBitwiseInstruction DUTRVCBitwiseFunctionBindings DUTRVCBitwiseReadIndices ReferenceBitwiseGuardExclusion ReferenceRFBitwiseData.
Module ReferenceCBPrimeTypes.
Definition targets3 : seq VarOrder.T := [::27524%num;27525%num;27526%num;27527%num;27528%num;27529%num;27530%num;27531%num;27532%num;27533%num;27534%num;27535%num;27536%num;27537%num;27538%num;27539%num;27540%num;27541%num;27542%num;27543%num;27544%num;27545%num;27546%num;27547%num;27548%num;27549%num;27550%num;27551%num;27552%num;27553%num;27554%num;27548%num;27549%num;27550%num;27551%num;27552%num;27553%num;27554%num;23624%num;23659%num;24197%num;27101%num;27102%num;27103%num;27104%num;27105%num;27106%num;27107%num;27108%num;27109%num;27110%num;27111%num;27112%num;27113%num;27114%num;27115%num;27116%num;27505%num;27506%num;27507%num;27508%num;27509%num;27510%num;27511%num;27512%num;27513%num;27514%num;27524%num;27525%num;27526%num;27527%num;27528%num;27529%num;27530%num;27531%num;27532%num;27533%num;27534%num;27535%num;27536%num;27537%num;27538%num;27539%num;27540%num;27541%num].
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
End Actual.
Print Assumptions type3.
End ReferenceCBPrimeTypes.
