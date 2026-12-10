From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts TypeFlowCertificates.
From NutProof Require DUTTrapRedirectBindings EffectiveWriteIntent NutCoreValidIfEdgeTypes ReferenceRFSharedTypeCertificates.
Module DUTTrapRedirect.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Ltac member := apply DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_pending;cbn[DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma frontier_type id typ : List.In(id,typ)DUTTrapRedirectBindings.DUTTrapRedirectBindings.frontier -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 intro Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=DUTTrapRedirectBindings.DUTTrapRedirectBindings.canonical_types. unfold DUTTrapRedirectBindings.DUTTrapRedirectBindings.checked_types in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member.
 move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Lemma bit_type id : id \in DUTTrapRedirectBindings.DUTTrapRedirectBindings.targets=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 intro Member. apply(checked_type_targets_sound DUTTrapRedirectBindings.DUTTrapRedirectBindings.frontier DUTTrapRedirectBindings.DUTTrapRedirectBindings.type_nodes DUTTrapRedirectBindings.DUTTrapRedirectBindings.targets(Fuint 1)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - apply List.Forall_forall. move=>[key typ]InFront. exact(frontier_type _ _ InFront).
 - apply(formal_node_equations_give_type_equations choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)DUTTrapRedirectBindings.DUTTrapRedirectBindings.type_nodes).
   apply List.Forall_forall. intros st InNodes.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTTrapRedirectBindings.DUTTrapRedirectBindings.type_tags InNodes.
   have Actual:=DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_pending st(DUTTrapRedirectBindings.DUTTrapRedirectBindings.type_included st InNodes).
   destruct st;try discriminate Tag. exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Actual).
 - exact DUTTrapRedirectBindings.DUTTrapRedirectBindings.type_flow.
 - exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member).
Qed.
Lemma bor_value sink left right lb rb :
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T left)(@Eref VarOrder.T right)))(LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp left(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 TE.vtyp right(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 Store.acc left(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::lb] ->
 Store.acc right(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::rb] ->
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::lb || rb].
Proof.
 move=>Member LT RT Left Right.
 have Eq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ Member.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ sink _ Eq (erefl true).
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LT RT !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Left Right in Value.
 destruct lb,rb;exact Value.
Qed.
Theorem trap_redirect : Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 41699%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 intro Trap.
 have [left leftValue]:=EffectiveWriteIntent.EffectiveWriteIntent.node_bit view 43244%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41543%num)) (@Eref VarOrder.T (43245%num))) ltac:(member)(bit_type 43244%num (erefl true)).
 have [right rightValue]:=EffectiveWriteIntent.EffectiveWriteIntent.node_bit view 43136%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43723%num)) (@Eref VarOrder.T (43314%num))) ltac:(member)(bit_type 43136%num (erefl true)).
 have [mou MouValue]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 41765%num 41418%num ltac:(member)(bit_type 41765%num (erefl true)).
 have First:=bor_value 43243%num 43244%num 42680%num left true ltac:(member)(bit_type 43244%num (erefl true))(bit_type 42680%num (erefl true)) leftValue Trap.
 rewrite orbT in First.
 have Second:=bor_value 42044%num 43243%num 43136%num true right ltac:(member)(bit_type 43243%num (erefl true))(bit_type 43136%num (erefl true)) First rightValue.
 change(Store.acc 42044%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Second.
 have Csr:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41764%num 42044%num 1 ltac:(member)(bit_type 41764%num (erefl true)).
 rewrite Second in Csr.
 change(Store.acc 41764%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Csr.
 have Eq41775:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41775%num (@Emux VarOrder.T (@Eref VarOrder.T (41764%num)) (@Eref VarOrder.T (41764%num)) (@Eref VarOrder.T (41762%num))) ltac:(member).
 have [_ V41775]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 41775%num _ Eq41775 (erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V41775. cbn[LoFirrtl.type_of_fexpr]in V41775.
 rewrite(bit_type 41764%num (erefl true))(bit_type 41762%num (erefl true)) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Csr in V41775.
 change(Store.acc 41775%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V41775.
 have Eq41699:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41699%num (@Emux VarOrder.T (@Eref VarOrder.T (41765%num)) (@Eref VarOrder.T (41765%num)) (@Eref VarOrder.T (41775%num))) ltac:(member).
 have [_ V41699]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 41699%num _ Eq41699 (erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V41699. cbn[LoFirrtl.type_of_fexpr]in V41699.
 rewrite(bit_type 41765%num (erefl true))(bit_type 41775%num (erefl true)) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref MouValue V41775 in V41699.
 destruct mou;exact V41699.
Qed.
End Actual.
Print Assumptions trap_redirect.
End DUTTrapRedirect.
