From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts ActualRegisterLane.
From NutProof Require ReferenceEventBindings ParameterizedRFTransitionCone DUTLSUMisalignmentStable ReferenceMemoryZeroWriteValues MscratchWriteOwnerZero.
Module ReferenceEventLocalEffects.






Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply NutProof.ReferenceEventBindings.ReferenceEventBindings.pending;cbn[NutProof.ReferenceEventBindings.ReferenceEventBindings.statements List.In];tauto.
Ltac field:=apply NutProof.ReferenceEventBindings.ReferenceEventBindings.field_type;cbn[NutProof.ReferenceEventBindings.ReferenceEventBindings.fields List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view.
Definition active:bool:= ~~is_zero(Store.acc 9772%num store)&& ~~is_zero(Store.acc 14810%num store).
Lemma node_ref sink source width:
 TE.vtyp source(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store sink(@Eref VarOrder.T source) ->
 Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fuint width)(Store.acc source store).
Proof.
 move=>Typ Node. have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ sink _ Node(erefl true).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value. by rewrite Typ in Value.
Qed.
Theorem actual_valid:Store.acc 8918%num store=[::active].
Proof.
 have N14620:=(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14620%num (@Econst VarOrder.T (Fuint 1) [:: false]) ltac:(member)).
 have[T14620 E14620]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 14620%num _ N14620(erefl true).
 change(TE.vtyp 14620%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T14620.
 change(Store.acc 14620%num store=[::false])in E14620.
 have N14621:=(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14621%num (@Emux VarOrder.T (@Eref VarOrder.T (14810%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)).
 have[T14621 E14621]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 14621%num _ N14621(erefl true).
 change(TE.vtyp 14621%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T14621.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E14621.
 cbn[LoFirrtl.type_of_fexpr Nat.max Nat.sub]in E14621.
 rewrite ?maxnn ?subnn ?zext0 in E14621.
 have BoolValue:Store.acc 14621%num store=[:: ~~is_zero(Store.acc 14810%num store)].
 { case:(is_zero(Store.acc 14810%num store))in E14621|-*;exact E14621. }
 clear E14621. rename BoolValue into E14621.
 have N14511:=(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14511%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14621%num)) (@Eref VarOrder.T (14620%num))) ltac:(member)).
 have[T14511 E14511]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 14511%num _ N14511(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in T14511. rewrite T14621 T14620 maxnn in T14511.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E14511. cbn[LoFirrtl.type_of_fexpr]in E14511. rewrite T14621 T14620 E14621 E14620 in E14511.
 have Root:Store.acc 14511%num store=[::active].
 { unfold active. case:(is_zero(Store.acc 9772%num store))in E14511|-*;case:(is_zero(Store.acc 14810%num store))in E14511|-*;exact E14511. }
 have Stage:=node_ref 10168%num 14511%num 1 T14511 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10168%num (@Eref VarOrder.T (14511%num)) ltac:(member)).
 have Relay:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 9920%num 10168%num 1 ltac:(member)ltac:(field).
 have Output:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8918%num 9920%num 1 ltac:(member)ltac:(field).
 by rewrite Output Relay Stage Root.
Qed.
Theorem actual_intrNO_zero:Store.acc 8915%num store=zeros 64.
Proof.
 have[_ Constant]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 14510%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14510%num (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(member))(erefl true).
 have Zero:is_zero(Store.acc 14510%num store)=true.
 { rewrite Constant NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. exact(zeros_is_zero 64). }
 have Stage:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 10167%num 14510%num Zero (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10167%num (@Eref VarOrder.T (14510%num)) ltac:(member)).
 have Relay:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 9919%num 10167%num Stage (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 9919%num (@Eref VarOrder.T (10167%num)) ltac:(member)).
 have Output:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8915%num 9919%num Relay (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8915%num (@Eref VarOrder.T (9919%num)) ltac:(member)).
 have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8915%num 9919%num 64 ltac:(member)ltac:(field).
 have Width:size(Store.acc 8915%num store)= 64 by rewrite Alias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Word:=is_zero_zeros Output. by rewrite Width in Word.
Qed.
Theorem actual_exception_instruction:
 Store.acc 8906%num store=
 if active then firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(zext 32(extract 31 0(Store.acc 14936%num store)))else zeros 64.
Proof.
 have N14614:=(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14614%num (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(member)).
 have[T14614 E14614]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 14614%num _ N14614(erefl true).
 change(TE.vtyp 14614%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in T14614.
 change(Store.acc 14614%num store=zeros 64)in E14614.
 have N14819:=(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14819%num (@Eprim_unop VarOrder.T (Uextr 31 0) (@Eref VarOrder.T (14936%num))) ltac:(member)).
 have[T14819 E14819]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 14819%num _ N14819(erefl true).
 change(TE.vtyp 14819%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32)in T14819.
 rewrite DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E14819.
 change(Store.acc 14819%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 14936%num store)))in E14819.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 32 _(size_extract 31 0 _))in E14819.
 have N14615:=(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14615%num (@Emux VarOrder.T (@Eref VarOrder.T (14810%num)) (@Eref VarOrder.T (14819%num)) (@Eref VarOrder.T (14614%num))) ltac:(member)).
 have[T14615 E14615]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 14615%num _ N14615(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in T14615. rewrite T14819 T14614 in T14615.
 change(TE.vtyp 14615%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in T14615.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E14615. cbn[LoFirrtl.type_of_fexpr]in E14615. rewrite T14819 T14614 E14819 E14614 in E14615.
 change(Store.acc 14615%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)
 (if ~~is_zero(Store.acc 14810%num store)then zext 32(extract 31 0(Store.acc 14936%num store))else zext 0(zeros 64)))in E14615.
 rewrite zext0 in E14615.
 have N14507:=(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14507%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14615%num)) (@Eref VarOrder.T (14614%num))) ltac:(member)).
 have[T14507 E14507]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 14507%num _ N14507(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in T14507. rewrite T14615 T14614 maxnn in T14507.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E14507. cbn[LoFirrtl.type_of_fexpr]in E14507. rewrite T14615 T14614 E14615 E14614 in E14507.
 rewrite ?zext0 in E14507.
 have Root:Store.acc 14507%num store=if active then firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(zext 32(extract 31 0(Store.acc 14936%num store)))else zeros 64.
 { unfold active. case:(is_zero(Store.acc 9772%num store))in E14507|-*;case:(is_zero(Store.acc 14810%num store))in E14507|-*;rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in E14507;exact E14507. }
 have Stage:=node_ref 10164%num 14507%num 64 T14507 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10164%num (@Eref VarOrder.T (14507%num)) ltac:(member)).
 have Relay:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 9916%num 10164%num 64 ltac:(member)ltac:(field).
 have Output:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8906%num 9916%num 64 ltac:(member)ltac:(field).
 rewrite Output Relay Stage Root !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 case:(active);by rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
End Actual.
End ReferenceEventLocalEffects.
Print Assumptions ReferenceEventLocalEffects.actual_valid.
Print Assumptions ReferenceEventLocalEffects.actual_intrNO_zero.
Print Assumptions ReferenceEventLocalEffects.actual_exception_instruction.
