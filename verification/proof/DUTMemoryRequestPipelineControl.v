From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryRequestPipelineControlBindings ActualRegisterLane DUTMemoryRequestPipelineControlTypes BooleanNodeZero BooleanNodeInactive ParameterizedRFTransitionCone.
Module DUTMemoryRequestPipelineControl.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.member_pending;cbn[DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.statements List.In];tauto.
Ltac typ:=apply DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.wire_type;cbn[DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.wires List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma fit_one_zero word :is_zero word=true ->LoCircuit.LoCircuit.fit(Fuint 1)word=[::false].
Proof.
 move=> Zero. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 destruct word as[|b rest];first reflexivity. rewrite is_zero_cons in Zero. move/andP:Zero=>[/eqP Same _]. subst b. by rewrite low_cons low0.
Qed.
Lemma alias_3700:Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 4325%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3700%num 4325%num 1 ltac:(member)ltac:(typ)). Qed.
Lemma alias_3622:Store.acc 3622%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3622%num 3566%num 1 ltac:(member)ltac:(typ)). Qed.
Lemma alias_106:Store.acc 106%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 106%num 105%num 1 ltac:(member)ltac:(typ)). Qed.
Lemma alias_3714:Store.acc 3714%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3595%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3714%num 3595%num 1 ltac:(member)ltac:(typ)). Qed.
Lemma alias_3595:Store.acc 3595%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3554%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3595%num 3554%num 1 ltac:(member)ltac:(typ)). Qed.
Lemma alias_269:Store.acc 269%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3656%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 269%num 3656%num 1 ltac:(member)ltac:(typ)). Qed.
Theorem query_capture_has_cpu_request :is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=> Active. case Zero:(is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have Input:Store.acc 106%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by rewrite alias_106 (fit_one_zero _ Zero).
 have T106:TE.vtyp 106%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T3713:TE.vtyp 3713%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T3730:TE.vtyp 3730%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTMemoryRequestPipelineControlTypes.DUTMemoryRequestPipelineControlTypes.node_type. cbn[DUTMemoryRequestPipelineControlTypes.DUTMemoryRequestPipelineControlTypes.targets List.In];tauto. }
 have T3626:TE.vtyp 3626%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTMemoryRequestPipelineControlTypes.DUTMemoryRequestPipelineControlTypes.node_type. cbn[DUTMemoryRequestPipelineControlTypes.DUTMemoryRequestPipelineControlTypes.targets List.In];tauto. }
 have N3730:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3730%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (106%num)) (@Eref VarOrder.T (3713%num))))ltac:(member).
 have N3729:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3729%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3730%num)) (@Eref VarOrder.T (3626%num))))ltac:(member).
 have Fire:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3730%num 106%num 3713%num T106 T3713(or_introl Input)N3730.
 have Capture:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3729%num 3730%num 3626%num T3730 T3626(or_introl Fire)N3729.
 rewrite Capture in Active. discriminate Active.
Qed.
Theorem output_capture_needs_query :is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=> Active. case Zero:(is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have Input:Store.acc 3622%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by rewrite alias_3622 (fit_one_zero _ Zero).
 have T3622:TE.vtyp 3622%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T3700:TE.vtyp 3700%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T3715:TE.vtyp 3715%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T4952:TE.vtyp 4952%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTMemoryRequestPipelineControlTypes.DUTMemoryRequestPipelineControlTypes.node_type. cbn[DUTMemoryRequestPipelineControlTypes.DUTMemoryRequestPipelineControlTypes.targets List.In];tauto. }
 have T4325:TE.vtyp 4325%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTMemoryRequestPipelineControlTypes.DUTMemoryRequestPipelineControlTypes.node_type. cbn[DUTMemoryRequestPipelineControlTypes.DUTMemoryRequestPipelineControlTypes.targets List.In];tauto. }
 have N4325:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4325%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3622%num)) (@Eref VarOrder.T (4952%num))))ltac:(member).
 have N3724:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3724%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3700%num)) (@Eref VarOrder.T (3715%num))))ltac:(member).
 have Exec:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4325%num 3622%num 4952%num T3622 T4952(or_introl Input)N4325.
 have Output:Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by rewrite alias_3700 Exec.
 have Capture:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3724%num 3700%num 3715%num T3700 T3715(or_introl Output)N3724.
 rewrite Capture in Active. discriminate Active.
Qed.
Theorem output_source :Store.acc 269%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)
 (if is_zero(Store.acc 3707%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 3554%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have T106:TE.vtyp 106%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T3714:TE.vtyp 3714%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3656%num((@Emux VarOrder.T (@Eref VarOrder.T (3707%num)) (@Eref VarOrder.T (106%num)) (@Eref VarOrder.T (3714%num))))ltac:(member).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node erefl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite T106 T3714 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 rewrite alias_269 Value alias_106 alias_3714 alias_3595.
 destruct(is_zero(Store.acc 3707%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));rewrite ?Nat.max_id ?subnn ?zext0;repeat rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent;reflexivity.
Qed.
End Actual.
Print Assumptions query_capture_has_cpu_request.
Print Assumptions output_capture_needs_query.
Print Assumptions output_source.
End DUTMemoryRequestPipelineControl.
