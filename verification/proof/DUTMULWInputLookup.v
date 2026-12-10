From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMULInputLookup DUTMULInputLookupBindings DUTMULInputLookupFacts DUTMULInputLookupTypes.
Module DUTMULWInputLookup.
Module I:=DUTMULInputLookup.DUTMULInputLookup.
Module B:=DUTMULInputLookupBindings.DUTMULInputLookupBindings.
Module F:=DUTMULInputLookupFacts.DUTMULInputLookupFacts.
Module T:=DUTMULInputLookupTypes.DUTMULInputLookupTypes.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp LoCircuit.LoCircuit.fit.
Ltac member:=cbn[B.statements List.In];tauto.
Ltac wide:=apply F.type65;cbn[B.targets65 List.In];tauto.
Definition frontier:=[::(41547%num,(Fuint 7,from_nat 7 8))].
Definition fields:=F.control_fields F.MulOp.
Lemma certificate:all(fun field=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target field.1(Fuint 1)[::field.2]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow frontier F.control_nodes))fields=true.
Proof. vm_compute. reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem control_value identifier bit:
 Store.acc 41547%num(L.lane_store view)=from_nat 7 8 ->
 List.In(identifier,bit)fields -> Store.acc identifier(L.lane_store view)=[::bit].
Proof.
 move=>Function Member.
 have Frontiers:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(V.view_types view)(L.lane_store view)frontier.
 { constructor;last constructor. split;last exact Function.
   apply(F.type7 view). cbn[B.targets7 List.In];tauto. }
 have Equations:=F.actual_nodes view F.control_nodes F.control_tags F.control_included.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ certificate Member.
 exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::](V.view_types view)(L.lane_store view)Frontiers Equations Check)).
Qed.
Theorem actual_inputs :
 Store.acc 41547%num(L.lane_store view)=from_nat 7 8 ->
 low 64(Store.acc 44400%num(L.lane_store view))=low 64(Store.acc 41549%num(L.lane_store view)) /\
 low 64(Store.acc 44398%num(L.lane_store view))=low 64(Store.acc 41548%num(L.lane_store view)).
Proof.
 move=>Function.
 have C44489:=control_value 44489%num true Function ltac:(cbn[fields F.control_fields List.In];tauto).
 have M44481:=I.mux_literal view 44481%num 44489%num 44488%num true ltac:(wide) C44489 ltac:(member).
 have C44487:=control_value 44487%num false Function ltac:(cbn[fields F.control_fields List.In];tauto).
 have M44480:=I.mux_literal view 44480%num 44487%num 44486%num false ltac:(wide) C44487 ltac:(member).
 have C44485:=control_value 44485%num false Function ltac:(cbn[fields F.control_fields List.In];tauto).
 have M44478:=I.mux_literal view 44478%num 44485%num 44484%num false ltac:(wide) C44485 ltac:(member).
 have C44483:=control_value 44483%num false Function ltac:(cbn[fields F.control_fields List.In];tauto).
 have M44476:=I.mux_literal view 44476%num 44483%num 44482%num false ltac:(wide) C44483 ltac:(member).
 have O44479:=I.or_value view 44479%num 44481%num 44480%num ltac:(wide) ltac:(wide) ltac:(member).
 have O44477:=I.or_value view 44477%num 44479%num 44478%num ltac:(wide) ltac:(wide) ltac:(member).
 have O44411:=I.or_value view 44411%num 44477%num 44476%num ltac:(wide) ltac:(wide) ltac:(member).
 have Alias44399:=I.reference view 44399%num 44411%num ltac:(wide) ltac:(member).
 have PT44400:=T.field_type view 44400%num(Fuint 65) ltac:(cbn[T.typed_fields List.In];tauto).
 have Port44400:=L.lane_reference_connection view 44400%num 44399%num 65 ltac:(apply B.pending;member) PT44400.
 have ST41549:=T.field_type view 41549%num(Fuint 64) ltac:(cbn[T.typed_fields List.In];tauto).
 have Cat41549:=I.cat_zero view 44488%num 41549%num ST41549 ltac:(member).
 have Result41549:low 64(Store.acc 44400%num(L.lane_store view))=low 64(zext 1(Store.acc 41549%num(L.lane_store view))).
 { rewrite Port44400 Alias44399 O44411 O44477 O44479 M44481 M44480 M44478 M44476 !I.or_zero_fit !P.fit_idempotent Cat41549 !P.fit_uint_low !low_low;reflexivity. }
 have C44473:=control_value 44473%num true Function ltac:(cbn[fields F.control_fields List.In];tauto).
 have M44465:=I.mux_literal view 44465%num 44473%num 44472%num true ltac:(wide) C44473 ltac:(member).
 have C44471:=control_value 44471%num false Function ltac:(cbn[fields F.control_fields List.In];tauto).
 have M44464:=I.mux_literal view 44464%num 44471%num 44470%num false ltac:(wide) C44471 ltac:(member).
 have C44469:=control_value 44469%num false Function ltac:(cbn[fields F.control_fields List.In];tauto).
 have M44462:=I.mux_literal view 44462%num 44469%num 44468%num false ltac:(wide) C44469 ltac:(member).
 have C44467:=control_value 44467%num false Function ltac:(cbn[fields F.control_fields List.In];tauto).
 have M44460:=I.mux_literal view 44460%num 44467%num 44466%num false ltac:(wide) C44467 ltac:(member).
 have O44463:=I.or_value view 44463%num 44465%num 44464%num ltac:(wide) ltac:(wide) ltac:(member).
 have O44461:=I.or_value view 44461%num 44463%num 44462%num ltac:(wide) ltac:(wide) ltac:(member).
 have O44410:=I.or_value view 44410%num 44461%num 44460%num ltac:(wide) ltac:(wide) ltac:(member).
 have Alias44397:=I.reference view 44397%num 44410%num ltac:(wide) ltac:(member).
 have PT44398:=T.field_type view 44398%num(Fuint 65) ltac:(cbn[T.typed_fields List.In];tauto).
 have Port44398:=L.lane_reference_connection view 44398%num 44397%num 65 ltac:(apply B.pending;member) PT44398.
 have ST41548:=T.field_type view 41548%num(Fuint 64) ltac:(cbn[T.typed_fields List.In];tauto).
 have Cat41548:=I.cat_zero view 44472%num 41548%num ST41548 ltac:(member).
 have Result41548:low 64(Store.acc 44398%num(L.lane_store view))=low 64(zext 1(Store.acc 41548%num(L.lane_store view))).
 { rewrite Port44398 Alias44397 O44410 O44461 O44463 M44465 M44464 M44462 M44460 !I.or_zero_fit !P.fit_idempotent Cat41548 !P.fit_uint_low !low_low;reflexivity. }
 split.
 - rewrite Result41549. apply to_Zpos_inj_ss;first by rewrite !size_low.
   rewrite -!(@to_Zpos_mod_pow2 _ 64) to_Zpos_zext;reflexivity.
 - rewrite Result41548. apply to_Zpos_inj_ss;first by rewrite !size_low.
   rewrite -!(@to_Zpos_mod_pow2 _ 64) to_Zpos_zext;reflexivity.
Qed.
End Actual.
Print Assumptions actual_inputs.
End DUTMULWInputLookup.
