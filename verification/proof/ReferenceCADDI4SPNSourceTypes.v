From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceRVCBitwiseSources.
From NutProof Require ReferenceRFStandardSourceLeaves ReferenceRFIndexedReadBindings ReferenceImmediateMuxSemantics ReferenceBitwiseImmediateI ReferenceRFBitwiseInstruction DUTRVCBitwiseFunctionBindings DUTRVCBitwiseReadIndices ReferenceBitwiseGuardExclusion ReferenceRFBitwiseData.
Module ReferenceCADDI4SPNSourceTypes.
Definition targets3:=ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.targets3++[::27515%num;27516%num;27517%num;27518%num;27519%num;27520%num;27521%num;27522%num].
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
End ReferenceCADDI4SPNSourceTypes.
