From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTBitwiseFunctionSelection DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic CSRRegisterSourceKindRoute CSRRegisterSourceKindDecode DUTDecoderSourceFault UIntForwardingFacts.
From NutProof Require Import LoExpressionFacts.
Module CSRCaptureFunctionFaultSplit.
Import DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma reserved_codes op clear reserved:
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->List.In reserved[::88;90] ->
 ((if clear then from_nat 7 op else from_nat 7 0)==from_nat 7 reserved)=false.
Proof.
 move=>Class Reserved. cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In]in Class.
 destruct Class as[Same|[Same|[Same|[Same|[Same|[Same|Impossible]]]]]];try contradiction;subst op;
 destruct clear;destruct Reserved as[Same|[Same|Impossible]];try contradiction;subst reserved;reflexivity.
Qed.
Theorem complete_fields op:
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 (Store.acc 50652%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 op /\
 Store.acc 50655%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3) ->
 Store.acc 49908%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 7 op else from_nat 7 0) /\
 Store.acc 49909%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 3 3 else from_nat 3 3).
Proof.
 move=>Class[Function FU].
 have [CopyFunction CopyFU]:=fault_copies view.
 have [_ [FS FV]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_50652 view.
 have [_ [US UV]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite (low_from_size _ _ FS) Function in FV. rewrite (low_from_size _ _ US) FU in UV.
 have [BaseType [BaseSize BaseExpr]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49952 view.
 rewrite (low_from_size _ _ BaseSize) in BaseExpr.
 have Base:Store.acc(49952%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) then from_nat 7 op else from_nat 7 0).
 { rewrite BaseExpr /DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49952 -FV CopyFunction. reflexivity. }
 have [_ [FUSize FUExpr]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 rewrite (low_from_size _ _ FUSize) /DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 -UV CopyFU in FUExpr.
 have E50008:=extra_equation view 6 (50008%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49999%num)) (@Econst VarOrder.T (Fuint 1) [:: true]))) Logic.eq_refl Logic.eq_refl.
 have E50007:=extra_equation view 7 (50007%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49999%num)) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]))) Logic.eq_refl Logic.eq_refl.
 have E50006:=extra_equation view 8 (50006%num) ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50008%num)) (@Eref VarOrder.T (50007%num)))) Logic.eq_refl Logic.eq_refl.
 have E50005:=extra_equation view 9 (50005%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49952%num)) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; true; true; false; true]))) Logic.eq_refl Logic.eq_refl.
 have E50004:=extra_equation view 10 (50004%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (50006%num)) (@Eref VarOrder.T (50005%num)))) Logic.eq_refl Logic.eq_refl.
 have E49994:=extra_equation view 11 (49994%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49952%num)) (@Econst VarOrder.T (Fuint 7) [:: false; true; false; true; true; false; true]))) Logic.eq_refl Logic.eq_refl.
 have Compare88:=equal_right_node choices phase [::] _ _ (50005%num)(49952%num) 7(from_nat 7 88) Logic.eq_refl BaseSize BaseType E50005.
 have Compare90:=equal_right_node choices phase [::] _ _ (49994%num)(49952%num) 7(from_nat 7 90) Logic.eq_refl BaseSize BaseType E49994.
 rewrite Base (reserved_codes op _ 88 Class (or_introl Logic.eq_refl)) in Compare88.
 rewrite Base (reserved_codes op _ 90 Class (or_intror(or_introl Logic.eq_refl))) in Compare90.
 have [T08 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ E50008 Logic.eq_refl.
 have [T07 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ E50007 Logic.eq_refl.
 have [T06 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ E50006 Logic.eq_refl.
 have [T05 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ E50005 Logic.eq_refl.
 change(TE.vtyp(50008%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T08.
 change(TE.vtyp(50007%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T07.
 change(TE.vtyp(50005%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T05.
 cbn[LoFirrtl.type_of_fexpr] in T06. rewrite T08 T07 in T06.
 have [_ Band]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ E50004 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Band. cbn[LoFirrtl.type_of_fexpr] in Band. rewrite T06 T05 in Band.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Band.
 cbn[LoFirrtl.ebinop_op] in Band. rewrite !zext0 in Band.
 change(Store.acc(50004%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc(50006%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc(50005%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)))) in Band.
 rewrite Compare88 UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB andbF in Band.
 have [_ [FinalSize Final]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49908 view.
 rewrite (low_from_size _ _ FinalSize) /DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49908 /DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49990 Compare90 /DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49992 Band in Final.
 cbn[is_zero] in Final. rewrite -BaseExpr in Final.
 have Same:Store.acc(49908%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc(49952%num)(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { destruct(is_zero(Store.acc(49991%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Final. }
 split;last exact FUExpr. by rewrite Same Base.
Qed.
Lemma operation_nonzero op:
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 from_nat 7 op<>from_nat 7 0.
Proof.
 cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In].
 move=>[Same|[Same|[Same|[Same|[Same|[Same|Impossible]]]]]];try contradiction;subst op;discriminate.
Qed.
Theorem function_selected_iff_clear op:
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 (Store.acc 50652%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 op /\
 Store.acc 50655%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3) ->
 (Store.acc 49908%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 op <->
 is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true).
Proof.
 move=>Class Base. have[Function _]:=complete_fields op Class Base.
 rewrite Function. case Clear:(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - split;move=>_;reflexivity.
 - split;move=>Impossible.
   + exfalso. exact(operation_nonzero op Class(Logic.eq_sym Impossible)).
   + discriminate Impossible.
Qed.
(* Exact source-level fault cause. Interrupt vector, frontend exception, and
   instruction-access fault are retained separately; this is a consequence of
   the actual view, never an added execution assumption. *)
Theorem capture_fault_cause:
 is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true <->
 is_zero(Store.acc 48349%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 is_zero(Store.acc 48372%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 is_zero(Store.acc 48497%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 rewrite(DUTDecoderSourceFault.DUTDecoderSourceFault.fault_characterization view).
 destruct(is_zero(Store.acc 48349%num(ActualRegisterLane.ActualRegisterLane.lane_store view))),
 (is_zero(Store.acc 48372%num(ActualRegisterLane.ActualRegisterLane.lane_store view))),
 (is_zero(Store.acc 48497%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));cbn;intuition discriminate.
Qed.
Theorem function_selected_iff_source_clear op:
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 (Store.acc 50652%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 op /\
 Store.acc 50655%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3) ->
 (Store.acc 49908%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 op <->
 is_zero(Store.acc 48349%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 is_zero(Store.acc 48372%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 is_zero(Store.acc 48497%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true).
Proof.
 move=>Class Base. rewrite(function_selected_iff_clear op Class Base).
 exact capture_fault_cause.
Qed.
End Actual.
Print Assumptions function_selected_iff_source_clear.
Print Assumptions complete_fields.
Print Assumptions capture_fault_cause.
Print Assumptions function_selected_iff_clear.
End CSRCaptureFunctionFaultSplit.
