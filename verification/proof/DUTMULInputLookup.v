From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMULInputLookupBindings DUTMULInputLookupFacts DUTMULInputLookupTypes.
Module DUTMULInputLookup.






Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp LoCircuit.LoCircuit.fit.
Ltac member:=cbn[NutProof.DUTMULInputLookupBindings.DUTMULInputLookupBindings.statements List.In];tauto.
Ltac wide:=apply NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.type65;cbn[NutProof.DUTMULInputLookupBindings.DUTMULInputLookupBindings.targets65 List.In];tauto.
Lemma or_zero_fit word:orB(LoCircuit.LoCircuit.fit(Fuint 65)word)(zeros 65)=LoCircuit.LoCircuit.fit(Fuint 65)word.
Proof. have Width:size(LoCircuit.LoCircuit.fit(Fuint 65)word)=65 by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Z:=orB0(LoCircuit.LoCircuit.fit(Fuint 65)word). rewrite Width in Z. exact Z. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma equation sink body:List.In(@Snode VarOrder.T sink body)NutProof.DUTMULInputLookupBindings.DUTMULInputLookupBindings.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)sink body.
Proof. move=>Member. exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _(NutProof.DUTMULInputLookupBindings.DUTMULInputLookupBindings.pending _ Member)). Qed.
Lemma reference sink source:
 TE.vtyp source(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 65 ->
 List.In(@Snode VarOrder.T sink(@Eref VarOrder.T source))NutProof.DUTMULInputLookupBindings.DUTMULInputLookupBindings.statements ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Typ Member. have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(equation sink _ Member)(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite Typ NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. exact Value.
Qed.
Lemma mux_literal sink guard lhs flag:
 TE.vtyp lhs(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 65 ->
 Store.acc guard(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::flag] ->
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T lhs)(@Econst VarOrder.T(Fuint 1)[::false])))NutProof.DUTMULInputLookupBindings.DUTMULInputLookupBindings.statements ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=if flag then LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc lhs(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))else zeros 65.
Proof.
 move=>LT Guard Member. have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(equation sink _ Member)(erefl true).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Guard in Value.
 destruct flag.
 - change(Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(zext 0(Store.acc lhs(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value. rewrite zext0 in Value. exact Value.
 - exact Value.
Qed.
Lemma or_value sink lhs rhs:
 TE.vtyp lhs(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 65 ->
 TE.vtyp rhs(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 65 ->
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)))NutProof.DUTMULInputLookupBindings.DUTMULInputLookupBindings.statements ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(orB(Store.acc lhs(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc rhs(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>LT RT Member. have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(equation sink _ Member)(erefl true).
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LT RT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 change(Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(orB(zext 0(Store.acc lhs(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(zext 0(Store.acc rhs(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))))in Value.
 rewrite !zext0 in Value. exact Value.
Qed.
Lemma cat_zero sink source:
 TE.vtyp source(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 ->
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bcat(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T source)))NutProof.DUTMULInputLookupBindings.DUTMULInputLookupBindings.statements ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(zext 1(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>ST Member. have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(equation sink _ Member)(erefl true).
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ST NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 exact Value.
Qed.
Theorem actual_inputs :
 Store.acc 41547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0 ->
 low 64(Store.acc 44400%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=low 64(Store.acc 41549%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 low 64(Store.acc 44398%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=low 64(Store.acc 41548%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Function.
 have C44489:=NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.control_value view NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.MulOp 44489%num true Function ltac:(cbn[NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44481:=mux_literal 44481%num 44489%num 44488%num true ltac:(wide) C44489 ltac:(member).
 have C44487:=NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.control_value view NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.MulOp 44487%num false Function ltac:(cbn[NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44480:=mux_literal 44480%num 44487%num 44486%num false ltac:(wide) C44487 ltac:(member).
 have C44485:=NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.control_value view NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.MulOp 44485%num false Function ltac:(cbn[NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44478:=mux_literal 44478%num 44485%num 44484%num false ltac:(wide) C44485 ltac:(member).
 have C44483:=NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.control_value view NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.MulOp 44483%num false Function ltac:(cbn[NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44476:=mux_literal 44476%num 44483%num 44482%num false ltac:(wide) C44483 ltac:(member).
 have O44479:=or_value 44479%num 44481%num 44480%num ltac:(wide) ltac:(wide) ltac:(member).
 have O44477:=or_value 44477%num 44479%num 44478%num ltac:(wide) ltac:(wide) ltac:(member).
 have O44411:=or_value 44411%num 44477%num 44476%num ltac:(wide) ltac:(wide) ltac:(member).
 have Alias44399:=reference 44399%num 44411%num ltac:(wide) ltac:(member).
 have PT44400:=NutProof.DUTMULInputLookupTypes.DUTMULInputLookupTypes.field_type view 44400%num(Fuint 65) ltac:(cbn[NutProof.DUTMULInputLookupTypes.DUTMULInputLookupTypes.typed_fields List.In];tauto).
 have Port44400:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44400%num 44399%num 65 ltac:(apply NutProof.DUTMULInputLookupBindings.DUTMULInputLookupBindings.pending;member) PT44400.
 have ST41549:=NutProof.DUTMULInputLookupTypes.DUTMULInputLookupTypes.field_type view 41549%num(Fuint 64) ltac:(cbn[NutProof.DUTMULInputLookupTypes.DUTMULInputLookupTypes.typed_fields List.In];tauto).
 have Cat41549:=cat_zero 44488%num 41549%num ST41549 ltac:(member).
 have Result41549:low 64(Store.acc 44400%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=low 64(zext 1(Store.acc 41549%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 { rewrite Port44400 Alias44399 O44411 O44477 O44479 M44481 M44480 M44478 M44476 !or_zero_fit !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent Cat41549 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !low_low;reflexivity. }
 have C44473:=NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.control_value view NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.MulOp 44473%num true Function ltac:(cbn[NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44465:=mux_literal 44465%num 44473%num 44472%num true ltac:(wide) C44473 ltac:(member).
 have C44471:=NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.control_value view NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.MulOp 44471%num false Function ltac:(cbn[NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44464:=mux_literal 44464%num 44471%num 44470%num false ltac:(wide) C44471 ltac:(member).
 have C44469:=NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.control_value view NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.MulOp 44469%num false Function ltac:(cbn[NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44462:=mux_literal 44462%num 44469%num 44468%num false ltac:(wide) C44469 ltac:(member).
 have C44467:=NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.control_value view NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.MulOp 44467%num false Function ltac:(cbn[NutProof.DUTMULInputLookupFacts.DUTMULInputLookupFacts.control_fields List.In];tauto).
 have M44460:=mux_literal 44460%num 44467%num 44466%num false ltac:(wide) C44467 ltac:(member).
 have O44463:=or_value 44463%num 44465%num 44464%num ltac:(wide) ltac:(wide) ltac:(member).
 have O44461:=or_value 44461%num 44463%num 44462%num ltac:(wide) ltac:(wide) ltac:(member).
 have O44410:=or_value 44410%num 44461%num 44460%num ltac:(wide) ltac:(wide) ltac:(member).
 have Alias44397:=reference 44397%num 44410%num ltac:(wide) ltac:(member).
 have PT44398:=NutProof.DUTMULInputLookupTypes.DUTMULInputLookupTypes.field_type view 44398%num(Fuint 65) ltac:(cbn[NutProof.DUTMULInputLookupTypes.DUTMULInputLookupTypes.typed_fields List.In];tauto).
 have Port44398:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44398%num 44397%num 65 ltac:(apply NutProof.DUTMULInputLookupBindings.DUTMULInputLookupBindings.pending;member) PT44398.
 have ST41548:=NutProof.DUTMULInputLookupTypes.DUTMULInputLookupTypes.field_type view 41548%num(Fuint 64) ltac:(cbn[NutProof.DUTMULInputLookupTypes.DUTMULInputLookupTypes.typed_fields List.In];tauto).
 have Cat41548:=cat_zero 44472%num 41548%num ST41548 ltac:(member).
 have Result41548:low 64(Store.acc 44398%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=low 64(zext 1(Store.acc 41548%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 { rewrite Port44398 Alias44397 O44410 O44461 O44463 M44465 M44464 M44462 M44460 !or_zero_fit !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent Cat41548 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !low_low;reflexivity. }
 split.
 - rewrite Result41549. apply to_Zpos_inj_ss;first by rewrite !size_low.
   rewrite -!(@to_Zpos_mod_pow2 _ 64) to_Zpos_zext;reflexivity.
 - rewrite Result41548. apply to_Zpos_inj_ss;first by rewrite !size_low.
   rewrite -!(@to_Zpos_mod_pow2 _ 64) to_Zpos_zext;reflexivity.
Qed.
End Actual.
Print Assumptions actual_inputs.
End DUTMULInputLookup.
