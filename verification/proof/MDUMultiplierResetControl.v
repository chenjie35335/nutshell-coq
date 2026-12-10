From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MDUMultiplierResetBindings MDUResetFrontendBindings MDUResetFrontendFields NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ParameterizedRFTransitionCone DUTFrontendPipelineBits.
Module MDUMultiplierResetControl.
Definition fields:seq(VarOrder.T*fgtyp):=[::(44403%num,Fuint 1);(41552%num,Fuint 1);(8010%num,Fuint 1)].
Definition checked_types:=match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all(fun field=>TE.find field.1 table==Some field.2)fields|None=>false end.
Lemma types_certificate:checked_types=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma field_type {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)fields ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=types_certificate. unfold checked_types in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Ltac member:=apply MDUMultiplierResetBindings.MDUMultiplierResetBindings.pending;cbn[MDUMultiplierResetBindings.MDUMultiplierResetBindings.statements List.In];tauto.
Ltac typ:=apply field_type;cbn[fields List.In];tauto.
Theorem actual_reset {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 44403%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have A:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44403%num 41552%num 1 ltac:(member)ltac:(typ).
 have B:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41552%num 8010%num 1 ltac:(member)ltac:(typ).
 have C:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8010%num 1297%num 1 ltac:(member)ltac:(typ).
 have Core:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1297%num 2%num 1
 ltac:(apply MDUResetFrontendBindings.MDUResetFrontendBindings.pending;cbn[MDUResetFrontendBindings.MDUResetFrontendBindings.statements List.In];tauto)
 ltac:(apply MDUResetFrontendFields.MDUResetFrontendFields.field_type;cbn[MDUResetFrontendFields.MDUResetFrontendFields.fields List.In];tauto).
 by rewrite A B C Core !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem actual_reset_bit {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 exists resetting,Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::resetting].
Proof.
 have Core:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1297%num 2%num 1
 ltac:(apply MDUResetFrontendBindings.MDUResetFrontendBindings.pending;cbn[MDUResetFrontendBindings.MDUResetFrontendBindings.statements List.In];tauto)
 ltac:(apply MDUResetFrontendFields.MDUResetFrontendFields.field_type;cbn[MDUResetFrontendFields.MDUResetFrontendFields.fields List.In];tauto).
 apply DUTFrontendPipelineBits.DUTFrontendPipelineBits.width_one_bit.
 by rewrite Core ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Print Assumptions actual_reset.
Print Assumptions actual_reset_bit.
End MDUMultiplierResetControl.
