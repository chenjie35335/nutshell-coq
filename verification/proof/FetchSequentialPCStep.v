From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require FetchSequentialPCBindings EffectiveWriteIntent ParameterizedRFTransitionCone.
Module FetchSequentialPCStep.





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.control_equation_pending;cbn[NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.control_equation_statements List.In];tauto.
Ltac field:=apply NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.field_type;cbn[NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.fields List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma mux39 sink guard left right:
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T left)(@Eref VarOrder.T right)))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp left(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39 ->TE.vtyp right(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39 ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)
 (if is_zero(Store.acc guard(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc right(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc left(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Pending TL TR.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ sink _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ Pending)(erefl true).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite TL TR maxnn Nat.max_id !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref subnn !zext0 in Value.
 case:(is_zero(Store.acc guard(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Theorem actual_next:
 Store.acc 51583%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(if is_zero(Store.acc 46594%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51582%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else (zext 7 (zeros 31 ++ [::true]))).
Proof.
 have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view 51583%num 39 46595%num NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_decl_prefix NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_decl_suffix NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_drive_prefix NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_drive_suffix NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_driver_body NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_decl_split NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_drive_split NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_reg_member NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_decl_before NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_decl_after NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_drive_after.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_driver_body choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 51583%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true))in Value.
 have Word:=Some_inj Value. rewrite -Word in Next.
 unfold NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_driver_body in Next. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Next.
 cbn[LoFirrtl.type_of_fexpr]in Next.
 have T:TE.vtyp 51582%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39 by field.
 rewrite T NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?maxnn ?Nat.max_id ?subnn !zext0 in Next.
 case:(is_zero(Store.acc 46594%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next|-*;exact Next.
Qed.
(* Normal accepted fetch word: real redirect, pending prediction and current
   prediction branches are excluded locally, without a PC equality premise. *)
Theorem accepted_unredirected_next:
 is_zero(Store.acc 46594%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 46593%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc 46719%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 51564%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 51636%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 51583%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51639%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Reset Request Ready Redirect Pending Prediction.
 have RequestReady:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 51654%num 46593%num 46719%num true true ltac:(member)ltac:(field)ltac:(field)Request Ready.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51626%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 46584%num)(@Eref VarOrder.T 51654%num))ltac:(member).
 have[_ Control]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51626%num _ Node(erefl true).
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Control. cbn[LoFirrtl.type_of_fexpr]in Control.
 have TL:TE.vtyp 46584%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 have TR:TE.vtyp 51654%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite TL TR RequestReady in Control.
 cbn[LoFirrtl.ebinop_op]in Control. rewrite !zext0 in Control.
 change(Store.acc 51626%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(orB(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))[::true]))in Control.
 have OrTrue word:firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(orB word[::true])=[::true].
 { rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. destruct word as[|b tail];first reflexivity. by rewrite orB_cons low_cons low0 orbT. }
 rewrite OrTrue in Control.
 rewrite actual_next Reset(mux39 51582%num 51626%num 51576%num 51583%num ltac:(member)ltac:(field)ltac:(field))Control.
 rewrite(mux39 51576%num 46584%num 46586%num 51637%num ltac:(member)ltac:(field)ltac:(field))Redirect.
 rewrite(mux39 51637%num 51564%num 51562%num 51638%num ltac:(member)ltac:(field)ltac:(field))Pending.
 rewrite(mux39 51638%num 51636%num 51640%num 51639%num ltac:(member)ltac:(field)ltac:(field))Prediction !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Lemma advance2:
 Store.acc 51650%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 39(LoFirrtl.addB_ext(Store.acc 51583%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 2 2)).
Proof.
 have TP:TE.vtyp 51583%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39 by field.
 have[TA Add]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51653%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51653%num(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 51583%num)(@Econst VarOrder.T(Fuint 2)(from_nat 2 2)))ltac:(member))(erefl true).
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Add.
 cbn[LoFirrtl.type_of_fexpr]in TA,Add. rewrite TP in TA,Add.
 have[_ Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51650%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51650%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 51653%num))ltac:(member))(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in Tail. rewrite TA in Tail.
 have Size:size(Store.acc 51653%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=40 by rewrite Add NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 51650%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(low(size(Store.acc 51653%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 51653%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Tail.
 rewrite Tail Size Add !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 39))(low_low _ (erefl true:39<=40)). reflexivity.
Qed.
Lemma advance4:
 Store.acc 51649%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 39(LoFirrtl.addB_ext(Store.acc 51583%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 4)).
Proof.
 have TP:TE.vtyp 51583%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39 by field.
 have[TA Add]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51652%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51652%num(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 51583%num)(@Econst VarOrder.T(Fuint 3)(from_nat 3 4)))ltac:(member))(erefl true).
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Add.
 cbn[LoFirrtl.type_of_fexpr]in TA,Add. rewrite TP in TA,Add.
 have[_ Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51649%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51649%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 51652%num))ltac:(member))(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in Tail. rewrite TA in Tail.
 have Size:size(Store.acc 51652%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=40 by rewrite Add NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 51649%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(low(size(Store.acc 51652%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 51652%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Tail.
 rewrite Tail Size Add !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 39))(low_low _ (erefl true:39<=40)). reflexivity.
Qed.
Theorem sequential_candidate:
 Store.acc 51639%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=
 if is_zero(extract 1 1(Store.acc 51583%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))then
 low 39(LoFirrtl.addB_ext(Store.acc 51583%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 4))else
 low 39(LoFirrtl.addB_ext(Store.acc 51583%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 2 2)).
Proof.
 have[_ Bit]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51651%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51651%num(@Eprim_unop VarOrder.T(Uextr 1 1)(@Eref VarOrder.T 51583%num))ltac:(member))(erefl true).
 change(Store.acc 51651%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 1 1(Store.acc 51583%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Bit.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 1 _(size_extract 1 1 _))in Bit.
 rewrite(mux39 51639%num 51651%num 51650%num 51649%num ltac:(member)ltac:(field)ltac:(field))Bit advance2 advance4.
 case:(is_zero(extract 1 1(Store.acc 51583%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))));by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (leqnn 39)).
Qed.
Theorem accepted_word_advance4:
 is_zero(Store.acc 46594%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 46593%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc 46719%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 51564%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc 51636%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(extract 1 1(Store.acc 51583%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=true ->
 Store.acc 51583%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=low 39(LoFirrtl.addB_ext(Store.acc 51583%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 4)).
Proof.
 move=>Reset Request Ready Redirect Pending Prediction Aligned.
 by rewrite(accepted_unredirected_next Reset Request Ready Redirect Pending Prediction)sequential_candidate Aligned NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (leqnn 39)).
Qed.
Theorem accepted_word_two_views {phase2 inputs2 states2}
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase2 states inputs2 states2):
 is_zero(Store.acc 46594%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 46593%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc 46719%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 51564%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc 51636%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(extract 1 1(Store.acc 51583%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=true ->
 Store.acc 51583%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=low 39(LoFirrtl.addB_ext(Store.acc 51583%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 4)).
Proof.
 move=>Reset Request Ready Redirect Pending Prediction Aligned.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after 51583%num 39 46595%num NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_decl_prefix NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view)NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_decl_split NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_decl_after NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_pending_frame.
 by rewrite Carry(accepted_word_advance4 Reset Request Ready Redirect Pending Prediction Aligned).
Qed.
End Actual.
Print Assumptions accepted_word_two_views.
Print Assumptions sequential_candidate.
Print Assumptions accepted_word_advance4.
Print Assumptions actual_next.
Print Assumptions accepted_unredirected_next.
End FetchSequentialPCStep.
