From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryOutputQueryClearBindings DUTMemoryRequestPipelineControl DUTLSExecMisaligned MemoryQueueStateCarry.
Module DUTMemoryOutputQueryClear.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac member:=apply DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.member_pending;cbn[DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.statements List.In];tauto.
Ltac typ:=apply DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.wire_type;cbn[DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.wires List.In];tauto.
Let T3700:TE.vtyp 3700%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3715:TE.vtyp 3715%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3589:TE.vtyp 3589%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3616:TE.vtyp 3616%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3731:TE.vtyp 3731%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3643:TE.vtyp 3643%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3642:TE.vtyp 3642%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let N3724:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3724%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3700%num)) (@Eref VarOrder.T (3715%num))))(DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.statement_by_index 0(erefl true)).
Let N3615:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3615%num ((@Emux VarOrder.T (@Eref VarOrder.T (3707%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (3715%num))))(DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.statement_by_index 1(erefl true)).
Let N4934:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4934%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3616%num)) (@Eref VarOrder.T (3700%num))))(DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.statement_by_index 3(erefl true)).
Let N4933:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4933%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (3643%num)) (@Eref VarOrder.T (3642%num))))(DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.statement_by_index 4(erefl true)).
Let N4316:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4316%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (4934%num)) (@Eref VarOrder.T (4933%num))))(DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.statement_by_index 5(erefl true)).
Theorem output_capture_clears_query:
 is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 3731%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Active.
 have A3715:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3715%num 3589%num 1(DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.statement_by_index 7(erefl true))T3715.
 have W3715:size(Store.acc 3715%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite A3715 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have A3700:=DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.alias_3700 view.
 have W3700:size(Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite A3700 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[a A]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ W3700.
 have[b Bword]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ W3715.
 have[_ Capture]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3724%num _ N3724(erefl true).
 rewrite value_binary in Capture. cbn[LoFirrtl.type_of_fexpr]in Capture.
 rewrite T3700 T3715 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref A Bword in Capture.
 have Both:a=true /\b=true.
 { destruct a,b;try (split;reflexivity);rewrite Capture in Active;discriminate Active. }
 destruct Both as[Atrue Btrue]. subst a;subst b.
 have[_ Ready]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3615%num _ N3615(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Ready. cbn[LoFirrtl.type_of_fexpr]in Ready.
 rewrite T3715 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Bword in Ready.
 have ReadyTrue:Store.acc 3615%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { destruct(is_zero(Store.acc 3707%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Ready. }
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3616%num 3615%num 1(DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.statement_by_index 2(erefl true))T3616.
 have One3616:Store.acc 3616%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by rewrite Alias ReadyTrue.
 have[Ty4934 One4934]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4934%num _ N4934(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in Ty4934. rewrite T3616 T3700 in Ty4934.
 change(TE.vtyp 4934%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in Ty4934.
 rewrite value_binary in One4934. cbn[LoFirrtl.type_of_fexpr]in One4934.
 rewrite T3616 T3700 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref One3616 A in One4934.
 change(Store.acc 4934%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in One4934.
 have[Ty4933 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4933%num _ N4933(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in Ty4933. rewrite T3643 T3642 in Ty4933.
 change(TE.vtyp 4933%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in Ty4933.
 have Clear:=DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4316%num 4934%num 4933%num Ty4934 Ty4933(or_introl One4934)N4316.
 have Final:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3731%num 4316%num 1(DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.statement_by_index 6(erefl true))T3731.
 by rewrite Final Clear.
Qed.
End Actual.
Print Assumptions output_capture_clears_query.
End DUTMemoryOutputQueryClear.
