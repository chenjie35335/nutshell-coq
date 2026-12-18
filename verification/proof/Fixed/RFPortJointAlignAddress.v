From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution.
From NutFixed Require Import TLBExecution.
From NutFixed Require Import MemoryDataRequest.
Module RFJointAlignAddress.
Import MemoryDataRequest.MemoryDataRequest.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Theorem address {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 80153%num(ActualRegisterLane.lane_store view)=zeros 3 ->
 Store.acc 80172%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(LoFirrtl.addB_ext(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 7574%num(ActualRegisterLane.lane_store view)))(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 7570%num(ActualRegisterLane.lane_store view)))).
Proof. move=>Idle.
 have T7574:TE.vtyp 7574%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T7570:TE.vtyp 7570%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T80141:TE.vtyp 80153%num(ActualFlatEdgeView.view_types view)=Fuint 3 by typed.
 have T8356:TE.vtyp 8356%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T8354:TE.vtyp 8354%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T76057:TE.vtyp 76069%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T76056:TE.vtyp 76068%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T80160:TE.vtyp 80172%num(ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T80291 := proj1 (ActualFlatEdgeView.view_nodes view 80303%num (@Evalidif VarOrder.T (@Eref VarOrder.T (80307%num)) (@Eref VarOrder.T (76069%num))) ltac:(apply statement_pending;change (List.In lo_module_0_stmt_18431 statements);cbn [statements List.In];tauto)).
 cbn [LoFirrtl.type_of_fexpr] in T80291. rewrite T76057 in T80291. cbn in T80291.
 have T80278 := proj1 (ActualFlatEdgeView.view_nodes view 80290%num (@Emux VarOrder.T (@Eref VarOrder.T (80295%num)) (@Eref VarOrder.T (76069%num)) (@Eref VarOrder.T (80303%num))) ltac:(apply statement_pending;change (List.In lo_module_0_stmt_18439 statements);cbn [statements List.In];tauto)).
 cbn [LoFirrtl.type_of_fexpr] in T80278. rewrite T76057 T80291 in T80278. cbn in T80278.
 have T80265 := proj1 (ActualFlatEdgeView.view_nodes view 80277%num (@Emux VarOrder.T (@Eref VarOrder.T (80282%num)) (@Eref VarOrder.T (76069%num)) (@Eref VarOrder.T (80290%num))) ltac:(apply statement_pending;change (List.In lo_module_0_stmt_18447 statements);cbn [statements List.In];tauto)).
 cbn [LoFirrtl.type_of_fexpr] in T80265. rewrite T76057 T80278 in T80265. cbn in T80265.
 have T80255 := proj1 (ActualFlatEdgeView.view_nodes view 80267%num (@Evalidif VarOrder.T (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (80271%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) (@Eref VarOrder.T (80277%num))) ltac:(apply statement_pending;change (List.In lo_module_0_stmt_18455 statements);cbn [statements List.In];tauto)).
 cbn [LoFirrtl.type_of_fexpr] in T80255. rewrite T80265 in T80255. cbn in T80255.
 have T80243 := proj1 (ActualFlatEdgeView.view_nodes view 80255%num (@Emux VarOrder.T (@Eref VarOrder.T (80258%num)) (@Eref VarOrder.T (76069%num)) (@Eref VarOrder.T (80267%num))) ltac:(apply statement_pending;change (List.In lo_module_0_stmt_18464 statements);cbn [statements List.In];tauto)).
 cbn [LoFirrtl.type_of_fexpr] in T80243. rewrite T76057 T80255 in T80243. cbn in T80243.
 have T80228 := proj1 (ActualFlatEdgeView.view_nodes view 80240%num (@Evalidif VarOrder.T (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (80125%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) (@Eref VarOrder.T (80255%num))) ltac:(apply statement_pending;change (List.In lo_module_0_stmt_18474 statements);cbn [statements List.In];tauto)).
 cbn [LoFirrtl.type_of_fexpr] in T80228. rewrite T80243 in T80228. cbn in T80228.
 have E8356:=reference view 8356%num 7574%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have [T75901 E75901]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 75913%num _ (ActualFlatEdgeView.view_nodes view 75913%num (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (8356%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T75901.
 rewrite ?T7574 ?T7570 ?T80141 ?T8356 ?T8354 ?T76057 ?T76056 ?T80160 ?T80228 in T75901. cbn in T75901.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E75901.
 cbn[LoFirrtl.type_of_fexpr]in E75901. rewrite ?T7574 ?T7570 ?T80141 ?T8356 ?T8354 ?T76057 ?T76056 ?T80160 ?T80228 in E75901.
 have E76057:=reference view 76069%num 75913%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have E8354:=reference view 8354%num 7570%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have E76056:=reference view 76068%num 8354%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have [T80353 E80353]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 80365%num _ (ActualFlatEdgeView.view_nodes view 80365%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (76069%num)) (@Eref VarOrder.T (76068%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T80353.
 rewrite ?T7574 ?T7570 ?T80141 ?T8356 ?T8354 ?T76057 ?T76056 ?T80160 ?T80228 ?T75901 in T80353. cbn in T80353.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E80353.
 cbn[LoFirrtl.type_of_fexpr]in E80353. rewrite ?T7574 ?T7570 ?T80141 ?T8356 ?T8354 ?T76057 ?T76056 ?T80160 ?T80228 ?T75901 in E80353.
 have [T80229 E80229]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 80241%num _ (ActualFlatEdgeView.view_nodes view 80241%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (80365%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T80229.
 rewrite ?T7574 ?T7570 ?T80141 ?T8356 ?T8354 ?T76057 ?T76056 ?T80160 ?T80228 ?T75901 ?T80353 in T80229. cbn in T80229.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E80229.
 cbn[LoFirrtl.type_of_fexpr]in E80229. rewrite ?T7574 ?T7570 ?T80141 ?T8356 ?T8354 ?T76057 ?T76056 ?T80160 ?T80228 ?T75901 ?T80353 in E80229.
 have [T80114 E80114]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 80126%num _ (ActualFlatEdgeView.view_nodes view 80126%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (80153%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T80114.
 rewrite ?T7574 ?T7570 ?T80141 ?T8356 ?T8354 ?T76057 ?T76056 ?T80160 ?T80228 ?T75901 ?T80353 ?T80229 in T80114. cbn in T80114.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E80114.
 cbn[LoFirrtl.type_of_fexpr]in E80114. rewrite ?T7574 ?T7570 ?T80141 ?T8356 ?T8354 ?T76057 ?T76056 ?T80160 ?T80228 ?T75901 ?T80353 ?T80229 in E80114.
 rewrite Idle in E80114. change(Store.acc 80126%num(ActualRegisterLane.lane_store view)=[::true])in E80114.
 have [T80159 E80159]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 80171%num _ (ActualFlatEdgeView.view_nodes view 80171%num (@Emux VarOrder.T (@Eref VarOrder.T (80126%num)) (@Eref VarOrder.T (80241%num)) (@Eref VarOrder.T (80240%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T80159.
 rewrite ?T7574 ?T7570 ?T80141 ?T8356 ?T8354 ?T76057 ?T76056 ?T80160 ?T80228 ?T75901 ?T80353 ?T80229 ?T80114 in T80159. cbn in T80159.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E80159.
 cbn[LoFirrtl.type_of_fexpr]in E80159. rewrite ?T7574 ?T7570 ?T80141 ?T8356 ?T8354 ?T76057 ?T76056 ?T80160 ?T80228 ?T75901 ?T80353 ?T80229 ?T80114 in E80159.
 have E80160:=reference view 80172%num 80171%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 rewrite ?E80160 ?E80159 ?E80114 ?E80229 ?E80353 ?E76056 ?E8354 ?E76057 ?E75901 ?E8356.
 cbn -[firrtl.LoCircuit.LoCircuit.fit zext low extract LoFirrtl.addB_ext].
 rewrite ?zext0 ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent ?extract_low64 ?extract_low39 ?tail65 ?fit39_over64 ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 reflexivity.
Qed.
Print Assumptions address.
End RFJointAlignAddress.
