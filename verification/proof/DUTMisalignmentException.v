From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts TypeFlowCertificates.
From NutProof Require DUTMisalignmentExceptionBindings EffectiveWriteIntent NutCoreValidIfEdgeTypes ReferenceRFSharedTypeCertificates.
From NutProof Require ImmediatePayloadNodeSemantics UIntBitwiseZero LoTypedNodeWidth.
Module DUTMisalignmentException.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Ltac member := apply DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.control_equation_pending;cbn[DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.control_equation_statements List.In];tauto.
Lemma fold_or_zero word : foldr orb false word= ~~is_zero word.
Proof.
 induction word as[|bit tail IH];first reflexivity.
 rewrite /= IH. destruct bit;reflexivity.
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma frontier_type id typ : List.In(id,typ)DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.frontier -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 intro Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.canonical_types. unfold DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.checked_types in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member.
 move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Lemma actual_type width targets (Flow:check_type_targets targets(Fuint width)(propagate_node_types DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_nodes(frontier_type_table DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.frontier))=true) id : id \in targets=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width.
Proof.
 intro Member. apply(checked_type_targets_sound DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.frontier DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_nodes targets(Fuint width)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - apply List.Forall_forall. move=>[key typ]InFront. exact(frontier_type _ _ InFront).
 - apply(formal_node_equations_give_type_equations choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_nodes).
   apply List.Forall_forall. intros st InNodes.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_tags InNodes.
   have Actual:=DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.control_equation_pending st(DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_included st InNodes).
   destruct st;try discriminate Tag. exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Actual).
 - exact Flow.
 - exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member).
Qed.
Lemma type1 id : id \in DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.targets1=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(actual_type 1 _ DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_flow1 id). Qed.
Lemma type2 id : id \in DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.targets2=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. exact(actual_type 2 _ DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_flow2 id). Qed.
Lemma type4 id : id \in DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.targets4=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4.
Proof. exact(actual_type 4 _ DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_flow4 id). Qed.
Lemma type8 id : id \in DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.targets8=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 8.
Proof. exact(actual_type 8 _ DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_flow8 id). Qed.
Lemma type16 id : id \in DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.targets16=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 16.
Proof. exact(actual_type 16 _ DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_flow16 id). Qed.
Lemma node_width sink body width : List.In(@Snode VarOrder.T sink body)(LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp sink(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width -> size(Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view))=width.
Proof. move=>Member Typ. exact(LoTypedNodeWidth.typed_node_value_width choices phase [::] _ _ sink body width(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink body Member)Typ). Qed.
Lemma wire_width sink source width : List.In(@Sfcnct VarOrder.T sink(@Eref VarOrder.T source))(LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp sink(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width -> size(Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view))=width.
Proof. move=>Member Typ. rewrite(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view sink source width Member Typ) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. exact(size_low _ _). Qed.
Lemma cat_zero sink left right lw rw :
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T left)(@Eref VarOrder.T right)))(LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp left(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint lw ->
 TE.vtyp right(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint rw ->
 size(Store.acc left(ActualRegisterLane.ActualRegisterLane.lane_store view))=lw ->
 size(Store.acc right(ActualRegisterLane.ActualRegisterLane.lane_store view))=rw ->
 is_zero(Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(Store.acc right(ActualRegisterLane.ActualRegisterLane.lane_store view)) && is_zero(Store.acc left(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Member LT RT LW RW.
 have Eq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ Member.
 have [_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ sink (@Eref VarOrder.T left)(@Eref VarOrder.T right)lw rw (Store.acc left(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc right(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl true)(erefl true)LT RT(erefl _)(erefl _)LW RW Eq.
 by rewrite Cat is_zero_cat.
Qed.
Lemma or_zero16 sink left right :
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T left)(@Eref VarOrder.T right)))(LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp left(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 16 ->
 TE.vtyp right(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 16 ->
 size(Store.acc left(ActualRegisterLane.ActualRegisterLane.lane_store view))= 16 ->
 size(Store.acc right(ActualRegisterLane.ActualRegisterLane.lane_store view))= 16 ->
 is_zero(Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(Store.acc left(ActualRegisterLane.ActualRegisterLane.lane_store view)) && is_zero(Store.acc right(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Member LT RT LW RW.
 have Eq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ Member.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ sink _ Eq (erefl true).
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LT RT !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn[LoFirrtl.ebinop_op Nat.max]in Value. rewrite ?maxnn ?subnn ?zext0 in Value.
 change(Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 16)(orB(Store.acc left(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc right(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
 have Width:size(orB(Store.acc left(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc right(ActualRegisterLane.ActualRegisterLane.lane_store view)))= 16 by rewrite size_orB LW RW maxnn.
 by rewrite Value(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width)UIntBitwiseZero.UIntBitwiseZero.or_zero_test.
Qed.
Theorem misalignment_exception :
 (Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] \/ Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]) ->
 Store.acc 42038%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 intro Fault.
 have W41522:=wire_width 41522%num 7995%num 1 ltac:(member)(type1 41522%num (erefl true)).
 have W41524:=wire_width 41524%num 41523%num 1 ltac:(member)(type1 41524%num (erefl true)).
 have W41525:=wire_width 41525%num 7997%num 1 ltac:(member)(type1 41525%num (erefl true)).
 have W41527:=wire_width 41527%num 41526%num 1 ltac:(member)(type1 41527%num (erefl true)).
 have W43290:=node_width 43290%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (41522%num)) (@Eref VarOrder.T (41524%num))) 2 ltac:(member)(type2 43290%num (erefl true)).
 have W43289:=node_width 43289%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (41525%num)) (@Eref VarOrder.T (41527%num))) 2 ltac:(member)(type2 43289%num (erefl true)).
 have W43288:=node_width 43288%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43290%num)) (@Eref VarOrder.T (43289%num))) 4 ltac:(member)(type4 43288%num (erefl true)).
 have W43287:=node_width 43287%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43292%num)) (@Eref VarOrder.T (43291%num))) 4 ltac:(member)(type4 43287%num (erefl true)).
 have W43279:=node_width 43279%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43288%num)) (@Eref VarOrder.T (43287%num))) 8 ltac:(member)(type8 43279%num (erefl true)).
 have W43280:=node_width 43280%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43282%num)) (@Eref VarOrder.T (43281%num))) 8 ltac:(member)(type8 43280%num (erefl true)).
 have W43277:=node_width 43277%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43280%num)) (@Eref VarOrder.T (43279%num))) 16 ltac:(member)(type16 43277%num (erefl true)).
 have W43278:=node_width 43278%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43294%num)) (@Eref VarOrder.T (43293%num))) 16 ltac:(member)(type16 43278%num (erefl true)).
 have Z43290:=cat_zero 43290%num 41522%num 41524%num 1 1 ltac:(member)(type1 41522%num (erefl true))(type1 41524%num (erefl true))W41522 W41524.
 have Z43289:=cat_zero 43289%num 41525%num 41527%num 1 1 ltac:(member)(type1 41525%num (erefl true))(type1 41527%num (erefl true))W41525 W41527.
 have Z43288:=cat_zero 43288%num 43290%num 43289%num 2 2 ltac:(member)(type2 43290%num (erefl true))(type2 43289%num (erefl true))W43290 W43289.
 have Z43279:=cat_zero 43279%num 43288%num 43287%num 4 4 ltac:(member)(type4 43288%num (erefl true))(type4 43287%num (erefl true))W43288 W43287.
 have Z43277:=cat_zero 43277%num 43280%num 43279%num 8 8 ltac:(member)(type8 43280%num (erefl true))(type8 43279%num (erefl true))W43280 W43279.
 have Z43251:=or_zero16 43251%num 43278%num 43277%num ltac:(member)(type16 43278%num (erefl true))(type16 43277%num (erefl true))W43278 W43277.
 have Nonzero:is_zero(Store.acc 43277%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { destruct Fault as[Load|Store].
   - have A:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41523%num 44971%num 1 ltac:(member)(type1 41523%num (erefl true)).
     have B:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41524%num 41523%num 1 ltac:(member)(type1 41524%num (erefl true)).
     rewrite A Load in B. change(Store.acc 41524%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in B.
     by rewrite Z43277 Z43279 Z43288 Z43290 B /= ?andbF.
   - have A:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41526%num 44972%num 1 ltac:(member)(type1 41526%num (erefl true)).
     have B:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41527%num 41526%num 1 ltac:(member)(type1 41527%num (erefl true)).
     rewrite A Store in B. change(Store.acc 41527%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in B.
     by rewrite Z43277 Z43279 Z43288 Z43289 B /= ?andbF. }
 have Eq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42038%num (@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43251%num))ltac:(member).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 42038%num _ Eq (erefl true).
 change(Store.acc 42038%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::foldr orb false(Store.acc 43251%num(ActualRegisterLane.ActualRegisterLane.lane_store view))])in Value.
 by rewrite fold_or_zero Z43251 Nonzero andbF in Value.
Qed.
End Actual.
Print Assumptions misalignment_exception.
End DUTMisalignmentException.
