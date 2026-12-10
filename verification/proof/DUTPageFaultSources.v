From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTPageFaultExceptionBindings DUTMisalignmentException DUTTrapRedirect EffectiveWriteIntent NutCoreValidIfEdgeTypes ReferenceRFSharedTypeCertificates.
Module DUTPageFaultSources.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Ltac member := apply DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.control_equation_pending;cbn[DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.control_equation_statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma field_type id : id \in DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.fields=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 intro Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.canonical_fields. unfold DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.checked_fields in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check (ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member).
 move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id(Fuint 1)Found).
Qed.
Lemma node_reference sink source :
 List.In(@Snode VarOrder.T sink(@Eref VarOrder.T source))(LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp source(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc source(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Member Typ.
 have Eq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ Member.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ sink _ Eq (erefl true).
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite Typ ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. exact Value.
Qed.
Theorem shared_sources : exists load_pf store_pf,
 Store.acc 1055%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::load_pf] /\
 Store.acc 1053%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::store_pf] /\
 Store.acc 44973%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::load_pf || store_pf] /\
 Store.acc 43204%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::load_pf] /\
 Store.acc 43202%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::store_pf].
Proof.
 have [load_pf Load]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 1055%num 3643%num ltac:(member)(field_type 1055%num (erefl true)).
 have [store_pf Store]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 1053%num 3642%num ltac:(member)(field_type 1053%num (erefl true)).
 have Combined:=DUTTrapRedirect.DUTTrapRedirect.bor_value view 3639%num 1055%num 1053%num load_pf store_pf ltac:(member)(field_type 1055%num (erefl true))(field_type 1053%num (erefl true))Load Store.
 have A1741:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1741%num 3639%num 1 ltac:(member)(field_type 1741%num (erefl true)).
 have A1049:=node_reference 1049%num 1741%num ltac:(member)(field_type 1741%num (erefl true)).
 have A1050:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1050%num 1049%num 1 ltac:(member)(field_type 1050%num (erefl true)).
 have A7937:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7937%num 1050%num 1 ltac:(member)(field_type 7937%num (erefl true)).
 have A41561:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41561%num 7937%num 1 ltac:(member)(field_type 41561%num (erefl true)).
 have A44943:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44943%num 41561%num 1 ltac:(member)(field_type 44943%num (erefl true)).
 have A45249:=node_reference 45249%num 44943%num ltac:(member)(field_type 44943%num (erefl true)).
 have A44973:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44973%num 45249%num 1 ltac:(member)(field_type 44973%num (erefl true)).
 have A1056:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1056%num 1055%num 1 ltac:(member)(field_type 1056%num (erefl true)).
 have A7942:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7942%num 1056%num 1 ltac:(member)(field_type 7942%num (erefl true)).
 have A41490:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41490%num 7942%num 1 ltac:(member)(field_type 41490%num (erefl true)).
 have A43129:=node_reference 43129%num 41490%num ltac:(member)(field_type 41490%num (erefl true)).
 have A43204:=node_reference 43204%num 43129%num ltac:(member)(DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.targets1 DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.type_flow1 43129%num (erefl true)).
 have A1054:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1054%num 1053%num 1 ltac:(member)(field_type 1054%num (erefl true)).
 have A7941:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7941%num 1054%num 1 ltac:(member)(field_type 7941%num (erefl true)).
 have A41489:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41489%num 7941%num 1 ltac:(member)(field_type 41489%num (erefl true)).
 have A43127:=node_reference 43127%num 41489%num ltac:(member)(field_type 41489%num (erefl true)).
 have A43202:=node_reference 43202%num 43127%num ltac:(member)(DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.targets1 DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.type_flow1 43127%num (erefl true)).
 exists load_pf,store_pf. apply(conj Load). apply(conj Store). split.
 - by rewrite A44973 A45249 A44943 A41561 A7937 A1050 A1049 A1741 Combined.
 - split.
   + by rewrite A43204 A43129 A41490 A7942 A1056 Load.
   + by rewrite A43202 A43127 A41489 A7941 A1054 Store.
Qed.
End Actual.
Print Assumptions shared_sources.
End DUTPageFaultSources.
