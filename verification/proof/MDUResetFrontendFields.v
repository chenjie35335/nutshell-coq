From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane MDUResetFrontendBindings NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes FetchQueueFields FetchQueueOutputs DUTIBFInvalidInput.
Module MDUResetFrontendFields.
Definition fields:seq(VarOrder.T*fgtyp):=[::(1343%num,Fuint 1);(1297%num,Fuint 1);(46399%num,Fuint 1);(2223%num,Fuint 1);(46484%num,Fuint 1);(48391%num,Fuint 1);(48505%num,Fuint 1);(46711%num,Fuint 1);(46569%num,Fuint 1);(46570%num,Fuint 1)].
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
Ltac member:=apply MDUResetFrontendBindings.MDUResetFrontendBindings.pending;cbn[MDUResetFrontendBindings.MDUResetFrontendBindings.statements List.In];tauto.
Ltac typ:=apply field_type;cbn[fields List.In];tauto.
Theorem reset_aliases {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 1343%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view) /\
 Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have Core:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1297%num 2%num 1 ltac:(member)ltac:(typ).
 have Front:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1343%num 2%num 1 ltac:(member)ltac:(typ).
 have Queue:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46399%num 1343%num 1 ltac:(member)ltac:(typ).
 rewrite Queue Front Core ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. by split.
Qed.
Theorem pipeline_invalid_disables_idu {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 46314%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 2223%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Invalid.
 have C0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 2223%num 46711%num 1 ltac:(member)ltac:(typ).
 have C1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46711%num 48505%num 1 ltac:(member)ltac:(typ).
 have C2:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 48505%num 48391%num 1 ltac:(member)ltac:(typ).
 have C3:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 48391%num 46484%num 1 ltac:(member)ltac:(typ).
 have C4:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46484%num 46314%num 1 ltac:(member)ltac:(typ).
 by rewrite C0 C1 C2 C3 C4 Invalid.
Qed.
Theorem empty_fetch_disables_ibf {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 47263%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 2 ->
 Store.acc 47261%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 2 ->
 Store.acc 47259%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Head Tail Full.
 have Frontier:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(FetchQueueOutputs.FetchQueueOutputs.frontier 0 0 false).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,FetchQueueOutputs.FetchQueueOutputs.frontier.
   constructor;first(split;[apply FetchQueueFields.FetchQueueFields.field_type;cbn[FetchQueueFields.FetchQueueFields.typed_fields List.In];tauto|exact Head]).
   constructor;first(split;[apply FetchQueueFields.FetchQueueFields.field_type;cbn[FetchQueueFields.FetchQueueFields.typed_fields List.In];tauto|exact Tail]).
   constructor;first(split;[apply FetchQueueFields.FetchQueueFields.field_type;cbn[FetchQueueFields.FetchQueueFields.typed_fields List.In];tauto|exact Full]). constructor. }
 have[OutputType Output]:=FetchQueueOutputs.FetchQueueOutputs.actual_control view 0 0 false 47773%num(Fuint 1)[::false] Logic.eq_refl Logic.eq_refl Frontier ltac:(cbn[FetchQueueOutputs.FetchQueueOutputs.targets List.In];tauto).
 have Wire:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46569%num 47773%num 1 ltac:(member)ltac:(typ).
 have Port:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46570%num 46569%num 1 ltac:(member)ltac:(typ).
 have Invalid:Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite Port Wire Output.
 exact(conj Invalid(DUTIBFInvalidInput.DUTIBFInvalidInput.no_output view Invalid)).
Qed.
Print Assumptions reset_aliases.
Print Assumptions pipeline_invalid_disables_idu.
Print Assumptions empty_fetch_disables_ibf.
End MDUResetFrontendFields.
