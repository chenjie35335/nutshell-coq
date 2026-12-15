From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require MDUInputPortFacts DUTMULHighResultFacts DUTMULInputLookup DUTMULInputLookupBindings DUTMULInputLookupFacts DUTMULInputLookupTypes.
Module DUTMULHighInputLookup.







Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp LoCircuit.LoCircuit.fit.
Ltac member:=cbn[NutProof.DUTMULInputLookupBindings.DUTMULInputLookupBindings.statements List.In];tauto.
Ltac wide:=apply NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.type65;cbn[NutProof.DUTMULInputLookupBindings.DUTMULInputLookupBindings.targets65 List.In];tauto.

Definition mode op:=NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.tag op.
Definition flag op n:bool:=mode op==n.
Definition left_signed op:=match op with NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.UnsignedUnsigned=>false|_=>true end.
Definition right_signed op:=match op with NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.SignedSigned=>true|_=>false end.
Definition encode signed word:=if signed then sext 1 word else zext 1 word.
Definition left_leaf op:VarOrder.T:=match op with NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.SignedSigned=>44486%num|NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.SignedUnsigned=>44484%num|NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.UnsignedUnsigned=>44482%num end.
Definition right_leaf op:VarOrder.T:=match op with NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.SignedSigned=>44470%num|NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.SignedUnsigned=>44468%num|NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.UnsignedUnsigned=>44466%num end.
Definition frontier op:=[::(41547%num,(Fuint 7,from_nat 7(mode op)))].
Definition fields op:seq(VarOrder.T*bool):=[::(44489%num,flag op 0);(44487%num,flag op 1);(44485%num,flag op 2);(44483%num,flag op 3);(44473%num,flag op 0);(44471%num,flag op 1);(44469%num,flag op 2);(44467%num,flag op 3)].
Lemma certificate op:all(fun field=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target field.1(Fuint 1)[::field.2]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier op)NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.control_nodes))(fields op)=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma fit_zero:LoCircuit.LoCircuit.fit(Fuint 65)(zeros 65)=zeros 65.
Proof. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(size_zeros _). Qed.
Lemma or_zero_left_fit word:orB(zeros 65)(LoCircuit.LoCircuit.fit(Fuint 65)word)=LoCircuit.LoCircuit.fit(Fuint 65)word.
Proof. have Width:size(LoCircuit.LoCircuit.fit(Fuint 65)word)=65 by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Z:=or0B(LoCircuit.LoCircuit.fit(Fuint 65)word). rewrite Width in Z. exact Z. Qed.
Lemma or_zero_zero:orB(zeros 65)(zeros 65)=zeros 65.
Proof. have Z:=or0B(zeros 65). by rewrite size_zeros in Z. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem control_value op identifier bit:
 Store.acc 41547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(mode op) ->
 List.In(identifier,bit)(fields op) -> Store.acc identifier(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::bit].
Proof.
 move=>Function Member.
 have Frontiers:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier op).
 { constructor;last constructor. split;last exact Function.
   apply(NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.type7 view). cbn[NutProof.DUTMULInputLookupBindings.DUTMULInputLookupBindings.targets7 List.In];tauto. }
 have Equations:=NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.actual_nodes view NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.control_nodes NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.control_tags NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.control_included.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate op)Member.
 exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)Frontiers Equations Check)).
Qed.
Lemma source_width right:
 size(Store.acc(if right then 41548%num else 41549%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=64.
Proof.
 destruct right.
 - have Eq:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41548%num 41413%num 64 ltac:(apply MDUInputPortsBindings.MDUInputPortsBindings.pending;cbn[MDUInputPortsBindings.MDUInputPortsBindings.statements List.In];tauto)ltac:(apply(MDUInputPortFacts.MDUInputPortFacts.field_type view);cbn[MDUInputPortFacts.MDUInputPortFacts.fields List.In];tauto).
   by rewrite Eq NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 - have Eq:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41549%num 41415%num 64 ltac:(apply MDUInputPortsBindings.MDUInputPortsBindings.pending;cbn[MDUInputPortsBindings.MDUInputPortsBindings.statements List.In];tauto)ltac:(apply(MDUInputPortFacts.MDUInputPortFacts.field_type view);cbn[MDUInputPortFacts.MDUInputPortFacts.fields List.In];tauto).
   by rewrite Eq NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Lemma cat_sign sink signid source:
 TE.vtyp source(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 ->
 size(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=64 ->
 List.In(@Snode VarOrder.T signid(@Eprim_unop VarOrder.T(Uextr 63 63)(@Eref VarOrder.T source)))NutProof.DUTMULInputLookupBindings.DUTMULInputLookupBindings.statements ->
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T signid)(@Eref VarOrder.T source)))NutProof.DUTMULInputLookupBindings.DUTMULInputLookupBindings.statements ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 1(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>ST SW SignMember CatMember.
 have[BitType Bit]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ signid _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _(NutProof.DUTMULInputLookupBindings.DUTMULInputLookupBindings.pending _ SignMember))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in BitType.
 change(Store.acc signid(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 63 63(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Bit.
 have SignWidth:size(extract 63 63(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))= 1 by rewrite size_extract.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 1 _ SignWidth)in Bit.
 have Sign:=extract_msb(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite SW in Sign.
 rewrite Sign in Bit.
 have[_ Cat]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ sink _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _(NutProof.DUTMULInputLookupBindings.DUTMULInputLookupBindings.pending _ CatMember))Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Cat. cbn[LoFirrtl.type_of_fexpr]in Cat.
 rewrite ST BitType !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Cat.
 change(Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(cat(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc signid(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Cat.
 rewrite Cat Bit. change(LoCircuit.LoCircuit.fit(Fuint 65)(sext 1(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=sext 1(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_sext SW.
Qed.
Lemma cat_unsigned sink source:
 TE.vtyp source(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 ->
 size(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=64 ->
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bcat(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T source)))NutProof.DUTMULInputLookupBindings.DUTMULInputLookupBindings.statements ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zext 1(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>ST SW Member. rewrite(NutProof.DUTMULInputLookup.DUTMULInputLookup.cat_zero view sink source ST Member).
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_zext SW.
Qed.
Theorem actual_inputs op:
 Store.acc 41547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(mode op) ->
 Store.acc 44400%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=encode(left_signed op)(Store.acc 41549%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 44398%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=encode(right_signed op)(Store.acc 41548%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Function.
 have C44489:=control_value op 44489%num(flag op 0)Function ltac:(destruct op;cbn[fields List.In];tauto).
 have M44481:=NutProof.DUTMULInputLookup.DUTMULInputLookup.mux_literal view 44481%num 44489%num 44488%num(flag op 0)ltac:(wide)C44489 ltac:(member).
 have C44487:=control_value op 44487%num(flag op 1)Function ltac:(destruct op;cbn[fields List.In];tauto).
 have M44480:=NutProof.DUTMULInputLookup.DUTMULInputLookup.mux_literal view 44480%num 44487%num 44486%num(flag op 1)ltac:(wide)C44487 ltac:(member).
 have C44485:=control_value op 44485%num(flag op 2)Function ltac:(destruct op;cbn[fields List.In];tauto).
 have M44478:=NutProof.DUTMULInputLookup.DUTMULInputLookup.mux_literal view 44478%num 44485%num 44484%num(flag op 2)ltac:(wide)C44485 ltac:(member).
 have C44483:=control_value op 44483%num(flag op 3)Function ltac:(destruct op;cbn[fields List.In];tauto).
 have M44476:=NutProof.DUTMULInputLookup.DUTMULInputLookup.mux_literal view 44476%num 44483%num 44482%num(flag op 3)ltac:(wide)C44483 ltac:(member).
 have O44479:=NutProof.DUTMULInputLookup.DUTMULInputLookup.or_value view 44479%num 44481%num 44480%num ltac:(wide)ltac:(wide)ltac:(member).
 have O44477:=NutProof.DUTMULInputLookup.DUTMULInputLookup.or_value view 44477%num 44479%num 44478%num ltac:(wide)ltac:(wide)ltac:(member).
 have O44411:=NutProof.DUTMULInputLookup.DUTMULInputLookup.or_value view 44411%num 44477%num 44476%num ltac:(wide)ltac:(wide)ltac:(member).
 have Alias44399:=NutProof.DUTMULInputLookup.DUTMULInputLookup.reference view 44399%num 44411%num ltac:(wide)ltac:(member).
 have PT44400:=NutProof.DUTMULInputLookupTypes.DUTMULInputLookupTypes.field_type view 44400%num(Fuint 65)ltac:(cbn[NutProof.DUTMULInputLookupTypes.DUTMULInputLookupTypes.typed_fields List.In];tauto).
 have Port44400:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44400%num 44399%num 65 ltac:(apply NutProof.DUTMULInputLookupBindings.DUTMULInputLookupBindings.pending;member)PT44400.
 have Selected41549:Store.acc 44400%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc(left_leaf op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { destruct op;rewrite Port44400 Alias44399 O44411 O44477 O44479 M44481 M44480 M44478 M44476;cbn[flag mode NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.tag left_leaf];rewrite ?or_zero_zero ?fit_zero ?or_zero_left_fit ?NutProof.DUTMULInputLookup.DUTMULInputLookup.or_zero_fit ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent;reflexivity. }
 have C44473:=control_value op 44473%num(flag op 0)Function ltac:(destruct op;cbn[fields List.In];tauto).
 have M44465:=NutProof.DUTMULInputLookup.DUTMULInputLookup.mux_literal view 44465%num 44473%num 44472%num(flag op 0)ltac:(wide)C44473 ltac:(member).
 have C44471:=control_value op 44471%num(flag op 1)Function ltac:(destruct op;cbn[fields List.In];tauto).
 have M44464:=NutProof.DUTMULInputLookup.DUTMULInputLookup.mux_literal view 44464%num 44471%num 44470%num(flag op 1)ltac:(wide)C44471 ltac:(member).
 have C44469:=control_value op 44469%num(flag op 2)Function ltac:(destruct op;cbn[fields List.In];tauto).
 have M44462:=NutProof.DUTMULInputLookup.DUTMULInputLookup.mux_literal view 44462%num 44469%num 44468%num(flag op 2)ltac:(wide)C44469 ltac:(member).
 have C44467:=control_value op 44467%num(flag op 3)Function ltac:(destruct op;cbn[fields List.In];tauto).
 have M44460:=NutProof.DUTMULInputLookup.DUTMULInputLookup.mux_literal view 44460%num 44467%num 44466%num(flag op 3)ltac:(wide)C44467 ltac:(member).
 have O44463:=NutProof.DUTMULInputLookup.DUTMULInputLookup.or_value view 44463%num 44465%num 44464%num ltac:(wide)ltac:(wide)ltac:(member).
 have O44461:=NutProof.DUTMULInputLookup.DUTMULInputLookup.or_value view 44461%num 44463%num 44462%num ltac:(wide)ltac:(wide)ltac:(member).
 have O44410:=NutProof.DUTMULInputLookup.DUTMULInputLookup.or_value view 44410%num 44461%num 44460%num ltac:(wide)ltac:(wide)ltac:(member).
 have Alias44397:=NutProof.DUTMULInputLookup.DUTMULInputLookup.reference view 44397%num 44410%num ltac:(wide)ltac:(member).
 have PT44398:=NutProof.DUTMULInputLookupTypes.DUTMULInputLookupTypes.field_type view 44398%num(Fuint 65)ltac:(cbn[NutProof.DUTMULInputLookupTypes.DUTMULInputLookupTypes.typed_fields List.In];tauto).
 have Port44398:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44398%num 44397%num 65 ltac:(apply NutProof.DUTMULInputLookupBindings.DUTMULInputLookupBindings.pending;member)PT44398.
 have Selected41548:Store.acc 44398%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc(right_leaf op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { destruct op;rewrite Port44398 Alias44397 O44410 O44461 O44463 M44465 M44464 M44462 M44460;cbn[flag mode NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.tag right_leaf];rewrite ?or_zero_zero ?fit_zero ?or_zero_left_fit ?NutProof.DUTMULInputLookup.DUTMULInputLookup.or_zero_fit ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent;reflexivity. }
 have ST1:=NutProof.DUTMULInputLookupTypes.DUTMULInputLookupTypes.field_type view 41549%num(Fuint 64)ltac:(cbn[NutProof.DUTMULInputLookupTypes.DUTMULInputLookupTypes.typed_fields List.In];tauto).
 have ST2:=NutProof.DUTMULInputLookupTypes.DUTMULInputLookupTypes.field_type view 41548%num(Fuint 64)ltac:(cbn[NutProof.DUTMULInputLookupTypes.DUTMULInputLookupTypes.typed_fields List.In];tauto).
 have SW1:=source_width false. have SW2:=source_width true.
 have LS1:=cat_sign 44486%num 44492%num 41549%num ST1 SW1 ltac:(member)ltac:(member).
 have LS2:=cat_sign 44484%num 44491%num 41549%num ST1 SW1 ltac:(member)ltac:(member).
 have LZ3:=cat_unsigned 44482%num 41549%num ST1 SW1 ltac:(member).
 have RS1:=cat_sign 44470%num 44475%num 41548%num ST2 SW2 ltac:(member)ltac:(member).
 have RZ2:=cat_unsigned 44468%num 41548%num ST2 SW2 ltac:(member).
 have RZ3:=cat_unsigned 44466%num 41548%num ST2 SW2 ltac:(member).
 have Sized:forall b word,size word=64 ->size(encode b word)=65.
 { move=>b word W. rewrite /encode. destruct b;[by rewrite size_sext W|by rewrite size_zext W]. }
 destruct op;split;rewrite ?Selected41549 ?Selected41548 /left_leaf /right_leaf /left_signed /right_signed /encode ?LS1 ?LS2 ?LZ3 ?RS1 ?RZ2 ?RZ3;
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width;rewrite ?size_sext ?size_zext ?SW1 ?SW2;reflexivity.
Qed.
End Actual.
Print Assumptions actual_inputs.
End DUTMULHighInputLookup.
