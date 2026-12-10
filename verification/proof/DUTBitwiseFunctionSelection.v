From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTBitwiseFunctionBindings DUTLSUAtomicSelectorBindings DecoderMaskSelectedLow DecoderMaskDisjoint DecoderMaskProjection DUTMemoryFunctionSelection DUTFunctionPriorityLane0 DUTFUPriorityLane0.
From NutProof Require Import TypeFlowCertificates.
Module DUTBitwiseFunctionSelection.
Import DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.
Lemma andB_cat n a b c d : size a=n -> size c=n ->
 andB(a++b)(c++d)=andB a c++andB b d.
Proof.
 elim:n a c=>[a c|n IH a c];intros A C.
 - destruct a,c;try discriminate;reflexivity.
 - destruct a as [|x a],c as [|y c];try discriminate.
   have A':size a=n by injection A.
   have C':size c=n by injection C.
   cbn[cat]. rewrite !andB_cons (IH _ _ A' C'). reflexivity.
Qed.
Lemma andB_narrow n padding word mask : size mask=n ->
 andB(low(n+padding)word)(zext padding mask)=zext padding(andB(low n word)mask).
Proof.
 intro Size.
 have Split: n+padding=size(low(n+padding)word) by rewrite size_low.
 rewrite -(cat_low_high Split) /zext.
 rewrite (andB_cat n _ _ _ _ (size_low _ _) Size).
 rewrite (low_low _ (leq_addr padding n)).
 have Zero:=andB0(high padding(low(n+padding)word)). rewrite size_high in Zero.
 rewrite Zero. reflexivity.
Qed.
Definition padded_facts r := size(mask32 r)=32 /\ size(literal32 r)=32 /\
 zext(64-mask_width r)(mask r)=zext 32(mask32 r) /\
 zext(64-literal_width r)(literal r)=zext 32(literal32 r) /\
 low 32(zext(64-mask_width r)(mask r))=mask32 r /\
 low 32(zext(64-literal_width r)(literal r))=literal32 r.
Lemma padded_rows : List.Forall padded_facts rows.
Proof. unfold rows;repeat (apply List.Forall_cons;[vm_compute;repeat constructor|]);constructor. Qed.
Lemma row_member r st : List.In r rows -> List.In st(row_nodes r) -> List.In st statements.
Proof.
 intros RM SM. unfold statements. apply List.in_or_app. left. apply List.in_concat.
 exists(row_nodes r). split;last exact SM. exact(List.in_map _ _ _ RM).
Qed.
Lemma raw_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (48390%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 exact(DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.wire_type choices phase previous inputs states view _ _ (or_introl Logic.eq_refl)).
Qed.
Lemma row_mask_node {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) r : List.In r rows ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(masked r)
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T(48390%num))(@Econst VarOrder.T(Fuint(mask_width r))(mask r))).
Proof. intro RM. apply(node_equation view). exact(row_member r _ RM (or_introl Logic.eq_refl)). Qed.
Lemma row_compare_node {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) r : List.In r rows ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(guard r)
 (@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint(literal_width r))(literal r))(@Eref VarOrder.T(masked r))).
Proof. intro RM. apply(node_equation view). exact(row_member r _ RM (or_intror(or_introl Logic.eq_refl))). Qed.
Definition pattern r store := andB(low 32(Store.acc(48390%num)store))(mask32 r)=literal32 r.
Lemma selected_pattern {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) r : List.In r rows ->
 is_zero(Store.acc(guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false -> pattern r(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 intros RM Active. have [MB [MS [LB LS]]]:=proj1(List.Forall_forall _ _) facts r RM.
 have [_ [_ [_ [_ [LowMask LowLiteral]]]]]:=proj1(List.Forall_forall _ _) padded_rows r RM.
 have Match:=DecoderMaskSelectedLow.DecoderMaskSelectedLow.selected_mask_low choices phase [::] _ _ (masked r)(guard r)(48390%num)64 32(mask_width r)(mask r)(literal_width r)(literal r)
 Logic.eq_refl (leq_trans MB (erefl true : 32<=64)) MS (leq_trans LB (erefl true : 32<=64)) LS (raw_type view)(row_mask_node view r RM)(row_compare_node view r RM)Active.
 rewrite LowMask LowLiteral in Match. exact Match.
Qed.
Lemma pattern_selected {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) r : List.In r rows ->
 pattern r(ActualRegisterLane.ActualRegisterLane.lane_store view) -> Store.acc(guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 intros RM Pattern. have [MB [MS [LB LS]]]:=proj1(List.Forall_forall _ _) facts r RM.
 have [MaskSize [_ [Mask64 [Literal64 _]]]]:=proj1(List.Forall_forall _ _) padded_rows r RM.
 apply(DecoderMaskSelectedLow.DecoderMaskSelectedLow.guard_from_mask_low choices phase [::] _ _ (masked r)(guard r)(48390%num)64(mask_width r)(mask r)(literal_width r)(literal r)
 (leq_trans MB (erefl true : 32<=64)) MS (leq_trans LB (erefl true : 32<=64)) LS (raw_type view)(row_mask_node view r RM)(row_compare_node view r RM)).
 rewrite Mask64 Literal64.
 rewrite (andB_narrow 32 32 _ _ MaskSize). by rewrite Pattern.
Qed.
Lemma in_take (A:Type) n (items:seq A) item : List.In item(take n items) -> List.In item items.
Proof.
 revert items. induction n as [|n IH];intros [|x xs] Member;try contradiction.
 destruct Member as [Same|Member];first (left;exact Same). right. exact(IH xs Member).
Qed.
Theorem preceding_zero {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 pattern(selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 List.Forall(fun r=>is_zero(Store.acc(guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(selected_index f)rows).
Proof.
 intros Ordinary Pattern. have SM:=selected_member f Ordinary.
 have [SelectedMask _]:=proj1(List.Forall_forall _ _) padded_rows (selected f) SM.
 apply List.Forall_forall. intros r Member.
 have RM:=in_take _ _ _ _ Member.
 have [RowMask _]:=proj1(List.Forall_forall _ _) padded_rows r RM.
 have Different:=TFN.all_list_member _ _ _ _ (preceding_disjoint f Ordinary) Member.
 case Active:(is_zero(Store.acc(guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 have Other:=selected_pattern view r RM Active.
 have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32 (low 32(Store.acc(48390%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))) (mask32(selected f))(mask32 r)(size_low _ _)SelectedMask RowMask.
 rewrite Pattern Other in Cross. by rewrite Cross eqxx in Different.
Qed.
Lemma first_hit (prefix:seq DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.row) chosen suffix store :
 List.Forall(fun r=>is_zero(Store.acc(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)store)=true)prefix ->
 is_zero(Store.acc(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard chosen)store)=false ->
 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_fold(prefix++chosen::suffix)store=from_nat 7(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_tag chosen) /\
 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_fold(prefix++chosen::suffix)store=DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_bits(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind chosen).
Proof.
 intro Prefix. induction Prefix as [|r rest Zero Rest IH];intro Active.
 - cbn[cat DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_fold DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_fold]. rewrite Active. split;reflexivity.
 - cbn[cat DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_fold DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_fold]. rewrite Zero. exact(IH Active).
Qed.
Definition chosen_row f := DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.Row(guard(selected f))(code f)DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU0.
Lemma table_split f : ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table=
 take(selected_index f)DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table ++ chosen_row f :: drop(selected_index f).+1 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table.
Proof. destruct f;vm_compute;intro Ordinary;try discriminate Ordinary;reflexivity. Qed.
Lemma prefix_guards f : ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 map DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(take(selected_index f)DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table)=map guard(take(selected_index f)rows).
Proof. destruct f;vm_compute;intro Ordinary;try discriminate Ordinary;reflexivity. Qed.
Lemma low_from_size n word : size word=n -> low n word=word.
Proof. intro Size. by rewrite -Size low_size. Qed.
Theorem normal_fields {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 pattern(selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc(50652%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(code f) /\
 Store.acc(50655%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0.
Proof.
 intros Ordinary Pattern.
 have Earlier:=preceding_zero view f Ordinary Pattern.
 have Selected:=pattern_selected view (selected f)(selected_member f Ordinary)Pattern.
 have Prefix:List.Forall(fun r=>is_zero(Store.acc(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(selected_index f)DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table).
 { apply List.Forall_forall. intros r Member.
   have Mapped:=List.in_map DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard _ _ Member.
   change(List.In (DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(map DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(take(selected_index f)DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table))) in Mapped.
   rewrite (prefix_guards f Ordinary) in Mapped.
   apply List.in_map_iff in Mapped as [binding [Same BM]].
   have Zero:=proj1(List.Forall_forall _ _)Earlier binding BM. by rewrite Same in Zero. }
 have Active:is_zero(Store.acc(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(chosen_row f))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { change(is_zero(Store.acc(guard(selected f))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false). by rewrite Selected. }
 have [Function FU]:=first_hit _ (chosen_row f)(drop(selected_index f).+1 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table) _ Prefix Active.
 rewrite -(table_split f Ordinary) in Function,FU.
 have [_ [FS FV]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_50652 view.
 have [_ [US UV]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite (low_from_size _ _ FS) DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_table_fold Function in FV.
 rewrite (low_from_size _ _ US) DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_table_fold FU in UV.
 split;[exact FV|exact UV].
Qed.
Lemma extra_equation {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) index sink body :
 nth (@Sskip VarOrder.T) extras index=(@Snode VarOrder.T sink body) -> index<size extras ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)sink body.
Proof.
 intros Same Bound. apply(node_equation view). unfold statements. apply List.in_or_app. right.
 rewrite -Same. exact(OriginalX0Assertion.nth_list_member _ _ _ _ Bound).
Qed.
Lemma fault_copies {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc(50653%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view) /\
 Store.acc(50656%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have E50654:=extra_equation view 0 (50654%num) ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (49964%num)) (@Eref VarOrder.T (48372%num)))) Logic.eq_refl Logic.eq_refl.
 have [T50654 V50654]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ E50654 Logic.eq_refl.
 have E50660:=extra_equation view 1 (50660%num) ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (49964%num)) (@Eref VarOrder.T (48372%num)))) Logic.eq_refl Logic.eq_refl.
 have [T50660 V50660]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ E50660 Logic.eq_refl.
 have E50657:=extra_equation view 2 (50657%num) ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (49964%num)) (@Eref VarOrder.T (48372%num)))) Logic.eq_refl Logic.eq_refl.
 have [T50657 V50657]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ E50657 Logic.eq_refl.
 have E50653:=extra_equation view 3 (50653%num) ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50654%num)) (@Eref VarOrder.T (48497%num)))) Logic.eq_refl Logic.eq_refl.
 have [T50653 V50653]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ E50653 Logic.eq_refl.
 have E50659:=extra_equation view 4 (50659%num) ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50660%num)) (@Eref VarOrder.T (48497%num)))) Logic.eq_refl Logic.eq_refl.
 have [T50659 V50659]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ E50659 Logic.eq_refl.
 have E50656:=extra_equation view 5 (50656%num) ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50657%num)) (@Eref VarOrder.T (48497%num)))) Logic.eq_refl Logic.eq_refl.
 have [T50656 V50656]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ E50656 Logic.eq_refl.
 split.
 - rewrite V50653 V50659 !LoExpressionFacts.value_binary. cbn[LoFirrtl.type_of_fexpr].
   rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref T50654 T50660 V50654 V50660. reflexivity.
 - rewrite V50656 V50659 !LoExpressionFacts.value_binary. cbn[LoFirrtl.type_of_fexpr].
   rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref T50657 T50660 V50657 V50660. reflexivity.
Qed.
Lemma equal_right_node choices phase path te store sink source width literal :
 size literal=width -> size(Store.acc source store)=width -> TE.vtyp source te=Fuint width ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T source)(@Econst VarOrder.T(Fuint width)literal)) ->
 Store.acc sink store=[::Store.acc source store==literal].
Proof.
 intros LiteralSize SourceSize SourceType Equation.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value. cbn[LoFirrtl.type_of_fexpr] in Value. rewrite SourceType in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.ebinop_op LoFirrtl.binop_bcmp] in Value.
 rewrite LiteralSize subnn zext0 in Value.
 rewrite SourceSize LiteralSize maxnn subnn !zext0 in Value. exact Value.
Qed.
Lemma code_not_reserved f clear reserved :
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 List.In reserved [::88;90] ->
 ((if clear then from_nat 7(code f) else from_nat 7 0)==from_nat 7 reserved)=false.
Proof.
 destruct f,clear;cbn[ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary];intro Ordinary;try discriminate Ordinary;
 intros [Same|[Same|Impossible]];try contradiction;subst reserved;reflexivity.
Qed.
Theorem complete_fields {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 pattern(selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc(49908%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) then from_nat 7(code f) else from_nat 7 0) /\
 Store.acc(49909%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) then from_nat 3 0 else from_nat 3 3).
Proof.
 intros Ordinary Pattern. have [Function FU]:=normal_fields view f Ordinary Pattern.
 have [CopyFunction CopyFU]:=fault_copies view.
 have [_ [FS FV]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_50652 view.
 have [_ [US UV]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite (low_from_size _ _ FS) Function in FV. rewrite (low_from_size _ _ US) FU in UV.
 have [BaseType [BaseSize BaseExpr]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49952 view.
 rewrite (low_from_size _ _ BaseSize) in BaseExpr.
 have Base:Store.acc(49952%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) then from_nat 7(code f) else from_nat 7 0).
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
 rewrite Base (code_not_reserved f _ 88 Ordinary (or_introl Logic.eq_refl)) in Compare88.
 rewrite Base (code_not_reserved f _ 90 Ordinary (or_intror(or_introl Logic.eq_refl))) in Compare90.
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
Print Assumptions normal_fields.
Print Assumptions complete_fields.
End DUTBitwiseFunctionSelection.
