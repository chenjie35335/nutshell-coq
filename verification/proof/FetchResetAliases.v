From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ParameterizedRFTransitionCone FetchResetAliasBindings NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ActualFlatEdgeView ActualRegisterLane.
Module FetchResetAliases.


Definition fields:seq(VarOrder.T*fgtyp):=[::(1343%num,Fuint 1);(46399%num,Fuint 1);(46594%num,Fuint 1);(1297%num,Fuint 1);(157%num,Fuint 1)].
Definition checked_types:=match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all(fun field=>TE.find field.1 table==Some field.2)fields|None=>false end.
Lemma types_certificate:checked_types=true. Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma field_type {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)fields ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=types_certificate. unfold checked_types in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac member:=apply FetchResetAliasBindings.FetchResetAliasBindings.pending;cbn[FetchResetAliasBindings.FetchResetAliasBindings.statements List.In];tauto.
Ltac typ:=apply field_type;cbn[fields List.In];tauto.
Lemma core_source:
 Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 2%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1297%num 2%num 1 ltac:(member)ltac:(typ)).
Qed.
Lemma shared_reset:
 Store.acc 1343%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have Shared:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1343%num 2%num 1 ltac:(member)ltac:(typ).
 by rewrite Shared core_source.
Qed.

Theorem queue_reset_equal:
 Store.acc 46399%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have Queue:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46399%num 1343%num 1 ltac:(member)ltac:(typ).
 by rewrite Queue shared_reset core_source ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem pc_reset_equal:
 Store.acc 46594%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have PC:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46594%num 1343%num 1 ltac:(member)ltac:(typ).
 by rewrite PC shared_reset core_source ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem cache_reset_equal:
 Store.acc 157%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have Cache:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 157%num 2%num 1 ltac:(member)ltac:(typ).
 by rewrite Cache core_source.
Qed.
Theorem actual_equal:
 Store.acc 157%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 46399%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) /\
 Store.acc 46399%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) /\
 Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 46594%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof. rewrite queue_reset_equal pc_reset_equal cache_reset_equal. repeat split;reflexivity. Qed.
End Actual.
Print Assumptions actual_equal.
End FetchResetAliases.
