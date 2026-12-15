From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require DUTSignedWordControl DUTUnsignedWordInputTypes Word32SignExtensionCone.
Module DUTSignedWordInputs.





Ltac member:=apply MDUDividerPortBindings.MDUDividerPortBindings.pending;cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma mux64 sink control left right bit:
 TE.vtyp left(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 ->TE.vtyp right(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 ->
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T control)(@Eref VarOrder.T left)(@Eref VarOrder.T right)))MDUDividerPortBindings.MDUDividerPortBindings.statements ->
 Store.acc control(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::bit] ->
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(if bit then Store.acc left(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc right(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>LT RT Member Control.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _(MDUDividerPortBindings.MDUDividerPortBindings.pending _ Member))Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LT RT maxnn Nat.max_id subnn !zext0 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Control in Value.
 destruct bit;exact Value.
Qed.
Theorem formatted_inputs tag:
 List.In tag[::12;14] ->Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 tag ->
 Store.acc 44390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Member Function.
 have[_[Word[Signed _]]]:=DUTSignedWordControl.DUTSignedWordControl.selected_controls view tag Member Function.
 have[_Left Left]:=Word32SignExtensionCone.Word32SignExtensionCone.value choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)41549%num 44456%num 44459%num 44458%num 44457%num 44454%num
 (MDUInputPorts.MDUInputPorts.field_type view 41549%num(Fuint 64)ltac:(cbn[MDUInputPorts.MDUInputPorts.fields List.In];tauto))
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44456%num(@Eprim_unop VarOrder.T(Uextr 31 0)(@Eref VarOrder.T 41549%num))ltac:(member))
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44459%num(@Eprim_unop VarOrder.T(Uextr 31 31)(@Eref VarOrder.T 44456%num))ltac:(member))
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44458%num(@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T 44459%num))ltac:(member))
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44457%num(@Emux VarOrder.T(@Eref VarOrder.T 44458%num)(@Econst VarOrder.T(Fuint 32)(ones 32))(@Econst VarOrder.T(Fuint 32)(zeros 32)))ltac:(member))
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44454%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 44457%num)(@Eref VarOrder.T 44456%num))ltac:(member)).
 have[_Right Right]:=Word32SignExtensionCone.Word32SignExtensionCone.value choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)41548%num 44448%num 44451%num 44450%num 44449%num 44446%num
 (MDUInputPorts.MDUInputPorts.field_type view 41548%num(Fuint 64)ltac:(cbn[MDUInputPorts.MDUInputPorts.fields List.In];tauto))
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44448%num(@Eprim_unop VarOrder.T(Uextr 31 0)(@Eref VarOrder.T 41548%num))ltac:(member))
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44451%num(@Eprim_unop VarOrder.T(Uextr 31 31)(@Eref VarOrder.T 44448%num))ltac:(member))
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44450%num(@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T 44451%num))ltac:(member))
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44449%num(@Emux VarOrder.T(@Eref VarOrder.T 44450%num)(@Econst VarOrder.T(Fuint 32)(ones 32))(@Econst VarOrder.T(Fuint 32)(zeros 32)))ltac:(member))
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44446%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 44449%num)(@Eref VarOrder.T 44448%num))ltac:(member)).
 have AL:=mux64 44452%num 44385%num 44454%num 44453%num true
 (NutProof.DUTUnsignedWordInputTypes.DUTUnsignedWordInputTypes.field_type view 44454%num ltac:(cbn[List.In];tauto))(NutProof.DUTUnsignedWordInputTypes.DUTUnsignedWordInputTypes.field_type view 44453%num ltac:(cbn[List.In];tauto))ltac:(cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto)Signed.
 have BL:=mux64 44444%num 44385%num 44446%num 44445%num true
 (NutProof.DUTUnsignedWordInputTypes.DUTUnsignedWordInputTypes.field_type view 44446%num ltac:(cbn[List.In];tauto))(NutProof.DUTUnsignedWordInputTypes.DUTUnsignedWordInputTypes.field_type view 44445%num ltac:(cbn[List.In];tauto))ltac:(cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto)Signed.
 have AP:=mux64 44389%num 44427%num 44452%num 41549%num true
 (NutProof.DUTUnsignedWordInputTypes.DUTUnsignedWordInputTypes.field_type view 44452%num ltac:(cbn[List.In];tauto))(MDUInputPorts.MDUInputPorts.field_type view 41549%num (Fuint 64) ltac:(cbn[MDUInputPorts.MDUInputPorts.fields List.In];tauto))ltac:(cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto)Word.
 have BP:=mux64 44387%num 44427%num 44444%num 41548%num true
 (NutProof.DUTUnsignedWordInputTypes.DUTUnsignedWordInputTypes.field_type view 44444%num ltac:(cbn[List.In];tauto))(MDUInputPorts.MDUInputPorts.field_type view 41548%num (Fuint 64) ltac:(cbn[MDUInputPorts.MDUInputPorts.fields List.In];tauto))ltac:(cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto)Word.
 have APort:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44390%num 44389%num 64 ltac:(member)
 (MDUDividerDividendAbsoluteValue.MDUDividerDividendAbsoluteValue.dividend_port_type view).
 have BPort:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44388%num 44387%num 64 ltac:(member)
 (MDUDividerAbsoluteValue.MDUDividerAbsoluteValue.divisor_port_type view).
 have Fits:forall word,LoCircuit.LoCircuit.fit(Fuint 64)(Word32SignExtensionFacts.Word32SignExtensionFacts.calculate word)=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate word.
 { move=>word. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(Word32SignExtensionFacts.Word32SignExtensionFacts.width word). }
 split;[rewrite APort AP AL Left|rewrite BPort BP BL Right];by rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent Fits.
Qed.
End Actual.
Print Assumptions formatted_inputs.
End DUTSignedWordInputs.
