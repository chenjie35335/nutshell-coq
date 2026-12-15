From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel NutCoreStatic.
From NutProof Require Import UIntResetMuxZero DUTMipCSRBindings RFInitializationBase ParameterizedRFTransitionCone MscratchWriteOwnerSignal ReferenceMemoryZeroWriteValues MscratchWriteOwnerZero.
Module DUTMipCSRZeroStep.









Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply NutProof.DUTMipCSRBindings.DUTMipCSRBindings.pending;cbn[NutProof.DUTMipCSRBindings.DUTMipCSRBindings.statements List.In];tauto.
Lemma initial_known k delay:NutProof.DUTMipCSRBindings.DUTMipCSRBindings.target k delay\in nut_initial_known.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma pending_frame k delay:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.target k delay))nut_pending.
Proof. apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=>Member. exact(nut_pending_targets_disjoint_initial_known(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.target k delay)Member(LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (initial_known k delay))). Qed.
Lemma fit_zero width word:is_zero word=true ->firrtl.LoCircuit.LoCircuit.fit(Fuint width)word=zeros width.
Proof. move=>Zero. have Z:=NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit(Fuint width)word Zero. have Width:size(firrtl.LoCircuit.LoCircuit.fit(Fuint width)word)=width by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. have Result:=is_zero_zeros Z. by rewrite Width in Result. Qed.
Theorem first_zero choices reset_inputs initial phase inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states)k delay:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->Store.acc(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.target k delay)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=>Init.
 have[state[Root[_ Next]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs initial lo_module_0_ports lo_module_0_stmts(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.target k delay)64 41545%num(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.decl_prefix k delay)(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.decl_suffix k delay)Logic.eq_refl(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.decl_split k delay)(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.decl_after k delay)(pending_frame k delay)Init.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.target k delay)64 41545%num(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.decl_prefix k delay)(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.decl_suffix k delay)state Root(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.decl_split k delay)(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.decl_after k delay)(pending_frame k delay).
 by rewrite Carry Next.
Qed.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem update_zero k:
 is_zero(Store.acc 43314%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->Store.acc(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.reg k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 is_zero(Store.acc(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.update k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>NoWrite Current. destruct k;cbn[NutProof.DUTMipCSRBindings.DUTMipCSRBindings.reg NutProof.DUTMipCSRBindings.DUTMipCSRBindings.update]in Current|-*.
 have Z43708:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43708%num 43314%num 43722%num ltac:(member)NoWrite.
 have Z43702:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43702%num 43708%num 43707%num ltac:(member)Z43708.
 have Z43710:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43710%num 43708%num 43714%num ltac:(member)Z43708.
 have Old:is_zero(Store.acc 41889%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Current zeros_is_zero.
 have Inner:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 43700%num 43710%num 43709%num 41889%num ltac:(rewrite Z43710;exact Old)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43700%num(@Emux VarOrder.T(@Eref VarOrder.T 43710%num)(@Eref VarOrder.T 43709%num)(@Eref VarOrder.T 41889%num))ltac:(member)).
 exact(NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 41987%num 43702%num 43701%num 43700%num ltac:(rewrite Z43702;exact Inner)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41987%num(@Emux VarOrder.T(@Eref VarOrder.T 43702%num)(@Eref VarOrder.T 43701%num)(@Eref VarOrder.T 43700%num))ltac:(member))).
Qed.
Theorem reset_zero:is_zero(Store.acc 41988%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 have[T44379 V44379]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 44379%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44379%num (@Econst VarOrder.T (Fuint 1) [:: false])ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44379.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V44379.
 change(Store.acc 44379%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 1)in V44379.
 have[T44378 V44378]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 44378%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44378%num (@Econst VarOrder.T (Fuint 1) [:: false])ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44378.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V44378.
 change(Store.acc 44378%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 1)in V44378.
 have[T44377 V44377]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 44377%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44377%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (44379%num)) (@Eref VarOrder.T (44378%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44377.
 rewrite T44379 T44378 in T44377.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V44377. cbn[LoFirrtl.type_of_fexpr]in V44377.
 rewrite T44379 T44378 V44379 V44378 in V44377.
 change(Store.acc 44377%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 2)in V44377.
 have[T44376 V44376]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 44376%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44376%num (@Econst VarOrder.T (Fuint 1) [:: false])ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44376.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V44376.
 change(Store.acc 44376%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 1)in V44376.
 have[T44370 V44370]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 44370%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44370%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (44377%num)) (@Eref VarOrder.T (44376%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44370.
 rewrite T44377 T44376 in T44370.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V44370. cbn[LoFirrtl.type_of_fexpr]in V44370.
 rewrite T44377 T44376 V44377 V44376 in V44370.
 change(Store.acc 44370%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 3)in V44370.
 have[T44375 V44375]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 44375%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44375%num (@Econst VarOrder.T (Fuint 1) [:: false])ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44375.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V44375.
 change(Store.acc 44375%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 1)in V44375.
 have[T44374 V44374]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 44374%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44374%num (@Econst VarOrder.T (Fuint 1) [:: false])ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44374.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V44374.
 change(Store.acc 44374%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 1)in V44374.
 have[T44373 V44373]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 44373%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44373%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (44375%num)) (@Eref VarOrder.T (44374%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44373.
 rewrite T44375 T44374 in T44373.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V44373. cbn[LoFirrtl.type_of_fexpr]in V44373.
 rewrite T44375 T44374 V44375 V44374 in V44373.
 change(Store.acc 44373%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 2)in V44373.
 have[T44372 V44372]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 44372%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44372%num (@Econst VarOrder.T (Fuint 1) [:: false])ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44372.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V44372.
 change(Store.acc 44372%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 1)in V44372.
 have[T44371 V44371]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 44371%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44371%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (44373%num)) (@Eref VarOrder.T (44372%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44371.
 rewrite T44373 T44372 in T44371.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V44371. cbn[LoFirrtl.type_of_fexpr]in V44371.
 rewrite T44373 T44372 V44373 V44372 in V44371.
 change(Store.acc 44371%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 3)in V44371.
 have[T44358 V44358]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 44358%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44358%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (44371%num)) (@Eref VarOrder.T (44370%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44358.
 rewrite T44371 T44370 in T44358.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V44358. cbn[LoFirrtl.type_of_fexpr]in V44358.
 rewrite T44371 T44370 V44371 V44370 in V44358.
 change(Store.acc 44358%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 6)in V44358.
 have[T44369 V44369]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 44369%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44369%num (@Econst VarOrder.T (Fuint 1) [:: false])ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44369.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V44369.
 change(Store.acc 44369%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 1)in V44369.
 have[T44368 V44368]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 44368%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44368%num (@Econst VarOrder.T (Fuint 1) [:: false])ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44368.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V44368.
 change(Store.acc 44368%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 1)in V44368.
 have[T44367 V44367]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 44367%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44367%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (44369%num)) (@Eref VarOrder.T (44368%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44367.
 rewrite T44369 T44368 in T44367.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V44367. cbn[LoFirrtl.type_of_fexpr]in V44367.
 rewrite T44369 T44368 V44369 V44368 in V44367.
 change(Store.acc 44367%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 2)in V44367.
 have[T44366 V44366]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 44366%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44366%num (@Econst VarOrder.T (Fuint 1) [:: false])ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44366.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V44366.
 change(Store.acc 44366%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 1)in V44366.
 have[T44360 V44360]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 44360%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44360%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (44367%num)) (@Eref VarOrder.T (44366%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44360.
 rewrite T44367 T44366 in T44360.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V44360. cbn[LoFirrtl.type_of_fexpr]in V44360.
 rewrite T44367 T44366 V44367 V44366 in V44360.
 change(Store.acc 44360%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 3)in V44360.
 have[T44365 V44365]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 44365%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44365%num (@Econst VarOrder.T (Fuint 1) [:: false])ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44365.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V44365.
 change(Store.acc 44365%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 1)in V44365.
 have[T44364 V44364]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 44364%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44364%num (@Econst VarOrder.T (Fuint 1) [:: false])ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44364.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V44364.
 change(Store.acc 44364%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 1)in V44364.
 have[T44363 V44363]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 44363%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44363%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (44365%num)) (@Eref VarOrder.T (44364%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44363.
 rewrite T44365 T44364 in T44363.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V44363. cbn[LoFirrtl.type_of_fexpr]in V44363.
 rewrite T44365 T44364 V44365 V44364 in V44363.
 change(Store.acc 44363%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 2)in V44363.
 have[T44362 V44362]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 44362%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44362%num (@Econst VarOrder.T (Fuint 1) [:: false])ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44362.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V44362.
 change(Store.acc 44362%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 1)in V44362.
 have[T44361 V44361]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 44361%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44361%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (44363%num)) (@Eref VarOrder.T (44362%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44361.
 rewrite T44363 T44362 in T44361.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V44361. cbn[LoFirrtl.type_of_fexpr]in V44361.
 rewrite T44363 T44362 V44363 V44362 in V44361.
 change(Store.acc 44361%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 3)in V44361.
 have[T44359 V44359]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 44359%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44359%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (44361%num)) (@Eref VarOrder.T (44360%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T44359.
 rewrite T44361 T44360 in T44359.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V44359. cbn[LoFirrtl.type_of_fexpr]in V44359.
 rewrite T44361 T44360 V44361 V44360 in V44359.
 change(Store.acc 44359%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 6)in V44359.
 have[T41988 V41988]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 41988%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41988%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (44359%num)) (@Eref VarOrder.T (44358%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T41988.
 rewrite T44359 T44358 in T41988.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V41988. cbn[LoFirrtl.type_of_fexpr]in V41988.
 rewrite T44359 T44358 V44359 V44358 in V41988.
 change(Store.acc 41988%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 12)in V41988.
 by rewrite V41988 zeros_is_zero.
Qed.
Lemma next_value k delay:
 Store.acc(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.target k delay)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(firrtl.LoCircuit.LoCircuit.value(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.driver k delay)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
Proof.
 have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.target k delay)64 41545%num(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.decl_prefix k delay)(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.decl_suffix k delay)(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.drive_prefix k delay)(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.drive_suffix k delay)(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.driver k delay)(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.decl_split k delay)(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.drive_split k delay)(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.is_reg k delay)(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.decl_before k delay)(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.decl_after k delay)(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.drive_after k delay).
 rewrite(firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.driver k delay)choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.target k delay))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)ltac:(destruct delay;reflexivity))in Value.
 injection Value as Same. by rewrite -Same in Next.
Qed.
Theorem next_zero k:
 is_zero(Store.acc 43314%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->Store.acc(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.reg k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 forall delay,Store.acc(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.target k delay)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 64.
Proof.
 move=>NoWrite Current delay. rewrite(next_value k delay). apply fit_zero. destruct delay.
 - cbn[NutProof.DUTMipCSRBindings.DUTMipCSRBindings.driver]. by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Current zeros_is_zero.
 - have Update:=update_zero k NoWrite Current.
   unfold NutProof.DUTMipCSRBindings.DUTMipCSRBindings.driver. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref. cbn[LoFirrtl.type_of_fexpr].
   destruct(TE.vtyp 41988%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view));destruct(TE.vtyp(NutProof.DUTMipCSRBindings.DUTMipCSRBindings.update k)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view));try reflexivity;
   case:(is_zero(Store.acc 41544%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));
   first[exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ Update)|exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext _ _ Update)|exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ reset_zero)|exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext _ _ reset_zero)].
Qed.
End Actual.
End DUTMipCSRZeroStep.
Print Assumptions DUTMipCSRZeroStep.update_zero.
Print Assumptions DUTMipCSRZeroStep.next_zero.
