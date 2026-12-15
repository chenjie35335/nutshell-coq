From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require DUTUnsignedWordControl DUTUnsignedWordInputTypes Word32SignExtensionCone.
Module DUTUnsignedWordInputs.





Ltac member:=apply MDUDividerPortBindings.MDUDividerPortBindings.pending;cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma unsigned_concat input lowid sink:
 List.In input[::41549%num;41548%num] ->
 List.In(@Snode VarOrder.T lowid(@Eprim_unop VarOrder.T(Uextr 31 0)(@Eref VarOrder.T input)))MDUDividerPortBindings.MDUDividerPortBindings.statements ->
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bcat(@Econst VarOrder.T(Fuint 32)(zeros 32))(@Eref VarOrder.T lowid)))MDUDividerPortBindings.MDUDividerPortBindings.statements ->
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=zext 32(low 32(Store.acc input(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Input Extract Concat.
 have[LT LV]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _(MDUDividerPortBindings.MDUDividerPortBindings.pending _ Extract))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in LT.
 change(Store.acc lowid(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc input(ActualRegisterLane.ActualRegisterLane.lane_store view))))in LV.
 rewrite(Word32SignExtensionCone.Word32SignExtensionCone.fit_extract 32 31 0 _ Logic.eq_refl)
 -(@low_as_extract 32 _ (Logic.eq_refl true))in LV.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _(MDUDividerPortBindings.MDUDividerPortBindings.pending _ Concat))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LT ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 change(Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(cat(Store.acc lowid(ActualRegisterLane.ActualRegisterLane.lane_store view))(zeros 32)))in Value.
 rewrite LV in Value. rewrite Value.
 change(LoCircuit.LoCircuit.fit(Fuint 64)(zext 32(low 32(Store.acc input(ActualRegisterLane.ActualRegisterLane.lane_store view))))=zext 32(low 32(Store.acc input(ActualRegisterLane.ActualRegisterLane.lane_store view)))).
 apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_zext size_low.
Qed.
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
 List.In tag[::13;15] ->Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 tag ->
 Store.acc 44390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zext 32(low 32(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) /\
 Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zext 32(low 32(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Member Function.
 have[_[Word[Signed _]]]:=DUTUnsignedWordControl.DUTUnsignedWordControl.selected_controls view tag Member Function.
 have Left:=unsigned_concat 41549%num 44455%num 44453%num ltac:(cbn[List.In];tauto)ltac:(cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto)ltac:(cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto).
 have Right:=unsigned_concat 41548%num 44447%num 44445%num ltac:(cbn[List.In];tauto)ltac:(cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto)ltac:(cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto).
 have AL:=mux64 44452%num 44385%num 44454%num 44453%num false
 (NutProof.DUTUnsignedWordInputTypes.DUTUnsignedWordInputTypes.field_type view 44454%num ltac:(cbn[List.In];tauto))(NutProof.DUTUnsignedWordInputTypes.DUTUnsignedWordInputTypes.field_type view 44453%num ltac:(cbn[List.In];tauto))ltac:(cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto)Signed.
 have BL:=mux64 44444%num 44385%num 44446%num 44445%num false
 (NutProof.DUTUnsignedWordInputTypes.DUTUnsignedWordInputTypes.field_type view 44446%num ltac:(cbn[List.In];tauto))(NutProof.DUTUnsignedWordInputTypes.DUTUnsignedWordInputTypes.field_type view 44445%num ltac:(cbn[List.In];tauto))ltac:(cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto)Signed.
 have AP:=mux64 44389%num 44427%num 44452%num 41549%num true
 (NutProof.DUTUnsignedWordInputTypes.DUTUnsignedWordInputTypes.field_type view 44452%num ltac:(cbn[List.In];tauto))(MDUInputPorts.MDUInputPorts.field_type view 41549%num (Fuint 64) ltac:(cbn[MDUInputPorts.MDUInputPorts.fields List.In];tauto))ltac:(cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto)Word.
 have BP:=mux64 44387%num 44427%num 44444%num 41548%num true
 (NutProof.DUTUnsignedWordInputTypes.DUTUnsignedWordInputTypes.field_type view 44444%num ltac:(cbn[List.In];tauto))(MDUInputPorts.MDUInputPorts.field_type view 41548%num (Fuint 64) ltac:(cbn[MDUInputPorts.MDUInputPorts.fields List.In];tauto))ltac:(cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto)Word.
 have APort:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44390%num 44389%num 64 ltac:(member)
 (MDUDividerDividendAbsoluteValue.MDUDividerDividendAbsoluteValue.dividend_port_type view).
 have BPort:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44388%num 44387%num 64 ltac:(member)
 (MDUDividerAbsoluteValue.MDUDividerAbsoluteValue.divisor_port_type view).
 have Fits:forall word,LoCircuit.LoCircuit.fit(Fuint 64)(zext 32(low 32 word))=zext 32(low 32 word).
 { move=>word. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_zext size_low. }
 split;[rewrite APort AP AL Left|rewrite BPort BP BL Right];by rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent Fits.
Qed.
End Actual.
Print Assumptions unsigned_concat.
Print Assumptions formatted_inputs.
End DUTUnsignedWordInputs.
