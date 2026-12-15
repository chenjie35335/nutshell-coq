From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceMRecognitionBindings ReferenceMInstructionFields RFWriteCone MscratchWriteOwnerZero.
Module ReferenceMRecognition.






Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc.
Ltac member:=cbn[NutProof.ReferenceMRecognitionBindings.ReferenceMRecognitionBindings.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma node_clear sink guard next:
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T next)))NutProof.ReferenceMRecognitionBindings.ReferenceMRecognitionBindings.statements ->
 (is_zero(Store.acc guard(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false \/is_zero(Store.acc next(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true) ->
 is_zero(Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Member Cause.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceMRecognitionBindings.ReferenceMRecognitionBindings.actual_node view _ _ Member)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 rewrite Value. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
 destruct(TE.vtyp next(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view));try reflexivity.
 case E:(is_zero(Store.acc guard(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - destruct Cause as[Active|Zero].
   + rewrite E in Active. discriminate Active.
   + exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ Zero).
 - apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext. reflexivity.
Qed.
Lemma gated_clear sink valid source:
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T valid)(@Eref VarOrder.T source)(@Econst VarOrder.T(Fuint 1)[::false])))NutProof.ReferenceMRecognitionBindings.ReferenceMRecognitionBindings.statements ->
 is_zero(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Member Zero.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceMRecognitionBindings.ReferenceMRecognitionBindings.actual_node view _ _ Member)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 rewrite Value. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
 destruct(TE.vtyp source(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view));try reflexivity.
 case:(is_zero(Store.acc valid(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext. reflexivity.
 - exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ Zero).
Qed.
Lemma alias_clear sink source:
 List.In(@Snode VarOrder.T sink(@Eref VarOrder.T source))NutProof.ReferenceMRecognitionBindings.ReferenceMRecognitionBindings.statements ->
 is_zero(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Member Zero.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceMRecognitionBindings.ReferenceMRecognitionBindings.actual_node view _ _ Member)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. rewrite Value. exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ Zero).
Qed.
(* A selected real M guard clears the recognition-failure ladder. No
   disjointness assumption about other instruction guards is needed. *)
Theorem selected_chain_clear op:
 is_zero(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 35948%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 destruct op;move=>Active.
 - change(is_zero(Store.acc 23433%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false)in Active.
   have Clear23:=node_clear 35971%num 23433%num 35972%num ltac:(member)(or_introl Active).
   have Clear22:=node_clear 35970%num 23352%num 35971%num ltac:(member)(or_intror Clear23).
   have Clear21:=node_clear 35969%num 23269%num 35970%num ltac:(member)(or_intror Clear22).
   have Clear20:=node_clear 35968%num 23191%num 35969%num ltac:(member)(or_intror Clear21).
   have Clear19:=node_clear 35967%num 23094%num 35968%num ltac:(member)(or_intror Clear20).
   have Clear18:=node_clear 35966%num 23013%num 35967%num ltac:(member)(or_intror Clear19).
   have Clear17:=node_clear 35965%num 22919%num 35966%num ltac:(member)(or_intror Clear18).
   have Clear16:=node_clear 35964%num 22838%num 35965%num ltac:(member)(or_intror Clear17).
   have Clear15:=node_clear 35963%num 22754%num 35964%num ltac:(member)(or_intror Clear16).
   have Clear14:=node_clear 35962%num 22654%num 35963%num ltac:(member)(or_intror Clear15).
   have Clear13:=node_clear 35961%num 22568%num 35962%num ltac:(member)(or_intror Clear14).
   have Clear12:=node_clear 35960%num 22472%num 35961%num ltac:(member)(or_intror Clear13).
   have Clear11:=node_clear 35959%num 22386%num 35960%num ltac:(member)(or_intror Clear12).
   have Clear10:=node_clear 35958%num 21070%num 35959%num ltac:(member)(or_intror Clear11).
   have Clear9:=node_clear 35957%num 20870%num 35958%num ltac:(member)(or_intror Clear10).
   have Clear8:=node_clear 35956%num 20863%num 35957%num ltac:(member)(or_intror Clear9).
   have Clear7:=node_clear 35955%num 20856%num 35956%num ltac:(member)(or_intror Clear8).
   have Clear6:=node_clear 35954%num 19917%num 35955%num ltac:(member)(or_intror Clear7).
   have Clear5:=node_clear 35953%num 18992%num 35954%num ltac:(member)(or_intror Clear6).
   have Clear4:=node_clear 35952%num 18066%num 35953%num ltac:(member)(or_intror Clear5).
   have Clear3:=node_clear 35951%num 17133%num 35952%num ltac:(member)(or_intror Clear4).
   have Clear2:=node_clear 35950%num 16207%num 35951%num ltac:(member)(or_intror Clear3).
   have Clear1:=node_clear 35949%num 15276%num 35950%num ltac:(member)(or_intror Clear2).
   have Clear0:=node_clear 35948%num 15269%num 35949%num ltac:(member)(or_intror Clear1).
   exact Clear0.
 - change(is_zero(Store.acc 23352%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false)in Active.
   have Clear22:=node_clear 35970%num 23352%num 35971%num ltac:(member)(or_introl Active).
   have Clear21:=node_clear 35969%num 23269%num 35970%num ltac:(member)(or_intror Clear22).
   have Clear20:=node_clear 35968%num 23191%num 35969%num ltac:(member)(or_intror Clear21).
   have Clear19:=node_clear 35967%num 23094%num 35968%num ltac:(member)(or_intror Clear20).
   have Clear18:=node_clear 35966%num 23013%num 35967%num ltac:(member)(or_intror Clear19).
   have Clear17:=node_clear 35965%num 22919%num 35966%num ltac:(member)(or_intror Clear18).
   have Clear16:=node_clear 35964%num 22838%num 35965%num ltac:(member)(or_intror Clear17).
   have Clear15:=node_clear 35963%num 22754%num 35964%num ltac:(member)(or_intror Clear16).
   have Clear14:=node_clear 35962%num 22654%num 35963%num ltac:(member)(or_intror Clear15).
   have Clear13:=node_clear 35961%num 22568%num 35962%num ltac:(member)(or_intror Clear14).
   have Clear12:=node_clear 35960%num 22472%num 35961%num ltac:(member)(or_intror Clear13).
   have Clear11:=node_clear 35959%num 22386%num 35960%num ltac:(member)(or_intror Clear12).
   have Clear10:=node_clear 35958%num 21070%num 35959%num ltac:(member)(or_intror Clear11).
   have Clear9:=node_clear 35957%num 20870%num 35958%num ltac:(member)(or_intror Clear10).
   have Clear8:=node_clear 35956%num 20863%num 35957%num ltac:(member)(or_intror Clear9).
   have Clear7:=node_clear 35955%num 20856%num 35956%num ltac:(member)(or_intror Clear8).
   have Clear6:=node_clear 35954%num 19917%num 35955%num ltac:(member)(or_intror Clear7).
   have Clear5:=node_clear 35953%num 18992%num 35954%num ltac:(member)(or_intror Clear6).
   have Clear4:=node_clear 35952%num 18066%num 35953%num ltac:(member)(or_intror Clear5).
   have Clear3:=node_clear 35951%num 17133%num 35952%num ltac:(member)(or_intror Clear4).
   have Clear2:=node_clear 35950%num 16207%num 35951%num ltac:(member)(or_intror Clear3).
   have Clear1:=node_clear 35949%num 15276%num 35950%num ltac:(member)(or_intror Clear2).
   have Clear0:=node_clear 35948%num 15269%num 35949%num ltac:(member)(or_intror Clear1).
   exact Clear0.
 - change(is_zero(Store.acc 23269%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false)in Active.
   have Clear21:=node_clear 35969%num 23269%num 35970%num ltac:(member)(or_introl Active).
   have Clear20:=node_clear 35968%num 23191%num 35969%num ltac:(member)(or_intror Clear21).
   have Clear19:=node_clear 35967%num 23094%num 35968%num ltac:(member)(or_intror Clear20).
   have Clear18:=node_clear 35966%num 23013%num 35967%num ltac:(member)(or_intror Clear19).
   have Clear17:=node_clear 35965%num 22919%num 35966%num ltac:(member)(or_intror Clear18).
   have Clear16:=node_clear 35964%num 22838%num 35965%num ltac:(member)(or_intror Clear17).
   have Clear15:=node_clear 35963%num 22754%num 35964%num ltac:(member)(or_intror Clear16).
   have Clear14:=node_clear 35962%num 22654%num 35963%num ltac:(member)(or_intror Clear15).
   have Clear13:=node_clear 35961%num 22568%num 35962%num ltac:(member)(or_intror Clear14).
   have Clear12:=node_clear 35960%num 22472%num 35961%num ltac:(member)(or_intror Clear13).
   have Clear11:=node_clear 35959%num 22386%num 35960%num ltac:(member)(or_intror Clear12).
   have Clear10:=node_clear 35958%num 21070%num 35959%num ltac:(member)(or_intror Clear11).
   have Clear9:=node_clear 35957%num 20870%num 35958%num ltac:(member)(or_intror Clear10).
   have Clear8:=node_clear 35956%num 20863%num 35957%num ltac:(member)(or_intror Clear9).
   have Clear7:=node_clear 35955%num 20856%num 35956%num ltac:(member)(or_intror Clear8).
   have Clear6:=node_clear 35954%num 19917%num 35955%num ltac:(member)(or_intror Clear7).
   have Clear5:=node_clear 35953%num 18992%num 35954%num ltac:(member)(or_intror Clear6).
   have Clear4:=node_clear 35952%num 18066%num 35953%num ltac:(member)(or_intror Clear5).
   have Clear3:=node_clear 35951%num 17133%num 35952%num ltac:(member)(or_intror Clear4).
   have Clear2:=node_clear 35950%num 16207%num 35951%num ltac:(member)(or_intror Clear3).
   have Clear1:=node_clear 35949%num 15276%num 35950%num ltac:(member)(or_intror Clear2).
   have Clear0:=node_clear 35948%num 15269%num 35949%num ltac:(member)(or_intror Clear1).
   exact Clear0.
 - change(is_zero(Store.acc 23191%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false)in Active.
   have Clear20:=node_clear 35968%num 23191%num 35969%num ltac:(member)(or_introl Active).
   have Clear19:=node_clear 35967%num 23094%num 35968%num ltac:(member)(or_intror Clear20).
   have Clear18:=node_clear 35966%num 23013%num 35967%num ltac:(member)(or_intror Clear19).
   have Clear17:=node_clear 35965%num 22919%num 35966%num ltac:(member)(or_intror Clear18).
   have Clear16:=node_clear 35964%num 22838%num 35965%num ltac:(member)(or_intror Clear17).
   have Clear15:=node_clear 35963%num 22754%num 35964%num ltac:(member)(or_intror Clear16).
   have Clear14:=node_clear 35962%num 22654%num 35963%num ltac:(member)(or_intror Clear15).
   have Clear13:=node_clear 35961%num 22568%num 35962%num ltac:(member)(or_intror Clear14).
   have Clear12:=node_clear 35960%num 22472%num 35961%num ltac:(member)(or_intror Clear13).
   have Clear11:=node_clear 35959%num 22386%num 35960%num ltac:(member)(or_intror Clear12).
   have Clear10:=node_clear 35958%num 21070%num 35959%num ltac:(member)(or_intror Clear11).
   have Clear9:=node_clear 35957%num 20870%num 35958%num ltac:(member)(or_intror Clear10).
   have Clear8:=node_clear 35956%num 20863%num 35957%num ltac:(member)(or_intror Clear9).
   have Clear7:=node_clear 35955%num 20856%num 35956%num ltac:(member)(or_intror Clear8).
   have Clear6:=node_clear 35954%num 19917%num 35955%num ltac:(member)(or_intror Clear7).
   have Clear5:=node_clear 35953%num 18992%num 35954%num ltac:(member)(or_intror Clear6).
   have Clear4:=node_clear 35952%num 18066%num 35953%num ltac:(member)(or_intror Clear5).
   have Clear3:=node_clear 35951%num 17133%num 35952%num ltac:(member)(or_intror Clear4).
   have Clear2:=node_clear 35950%num 16207%num 35951%num ltac:(member)(or_intror Clear3).
   have Clear1:=node_clear 35949%num 15276%num 35950%num ltac:(member)(or_intror Clear2).
   have Clear0:=node_clear 35948%num 15269%num 35949%num ltac:(member)(or_intror Clear1).
   exact Clear0.
 - change(is_zero(Store.acc 23094%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false)in Active.
   have Clear19:=node_clear 35967%num 23094%num 35968%num ltac:(member)(or_introl Active).
   have Clear18:=node_clear 35966%num 23013%num 35967%num ltac:(member)(or_intror Clear19).
   have Clear17:=node_clear 35965%num 22919%num 35966%num ltac:(member)(or_intror Clear18).
   have Clear16:=node_clear 35964%num 22838%num 35965%num ltac:(member)(or_intror Clear17).
   have Clear15:=node_clear 35963%num 22754%num 35964%num ltac:(member)(or_intror Clear16).
   have Clear14:=node_clear 35962%num 22654%num 35963%num ltac:(member)(or_intror Clear15).
   have Clear13:=node_clear 35961%num 22568%num 35962%num ltac:(member)(or_intror Clear14).
   have Clear12:=node_clear 35960%num 22472%num 35961%num ltac:(member)(or_intror Clear13).
   have Clear11:=node_clear 35959%num 22386%num 35960%num ltac:(member)(or_intror Clear12).
   have Clear10:=node_clear 35958%num 21070%num 35959%num ltac:(member)(or_intror Clear11).
   have Clear9:=node_clear 35957%num 20870%num 35958%num ltac:(member)(or_intror Clear10).
   have Clear8:=node_clear 35956%num 20863%num 35957%num ltac:(member)(or_intror Clear9).
   have Clear7:=node_clear 35955%num 20856%num 35956%num ltac:(member)(or_intror Clear8).
   have Clear6:=node_clear 35954%num 19917%num 35955%num ltac:(member)(or_intror Clear7).
   have Clear5:=node_clear 35953%num 18992%num 35954%num ltac:(member)(or_intror Clear6).
   have Clear4:=node_clear 35952%num 18066%num 35953%num ltac:(member)(or_intror Clear5).
   have Clear3:=node_clear 35951%num 17133%num 35952%num ltac:(member)(or_intror Clear4).
   have Clear2:=node_clear 35950%num 16207%num 35951%num ltac:(member)(or_intror Clear3).
   have Clear1:=node_clear 35949%num 15276%num 35950%num ltac:(member)(or_intror Clear2).
   have Clear0:=node_clear 35948%num 15269%num 35949%num ltac:(member)(or_intror Clear1).
   exact Clear0.
 - change(is_zero(Store.acc 23013%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false)in Active.
   have Clear18:=node_clear 35966%num 23013%num 35967%num ltac:(member)(or_introl Active).
   have Clear17:=node_clear 35965%num 22919%num 35966%num ltac:(member)(or_intror Clear18).
   have Clear16:=node_clear 35964%num 22838%num 35965%num ltac:(member)(or_intror Clear17).
   have Clear15:=node_clear 35963%num 22754%num 35964%num ltac:(member)(or_intror Clear16).
   have Clear14:=node_clear 35962%num 22654%num 35963%num ltac:(member)(or_intror Clear15).
   have Clear13:=node_clear 35961%num 22568%num 35962%num ltac:(member)(or_intror Clear14).
   have Clear12:=node_clear 35960%num 22472%num 35961%num ltac:(member)(or_intror Clear13).
   have Clear11:=node_clear 35959%num 22386%num 35960%num ltac:(member)(or_intror Clear12).
   have Clear10:=node_clear 35958%num 21070%num 35959%num ltac:(member)(or_intror Clear11).
   have Clear9:=node_clear 35957%num 20870%num 35958%num ltac:(member)(or_intror Clear10).
   have Clear8:=node_clear 35956%num 20863%num 35957%num ltac:(member)(or_intror Clear9).
   have Clear7:=node_clear 35955%num 20856%num 35956%num ltac:(member)(or_intror Clear8).
   have Clear6:=node_clear 35954%num 19917%num 35955%num ltac:(member)(or_intror Clear7).
   have Clear5:=node_clear 35953%num 18992%num 35954%num ltac:(member)(or_intror Clear6).
   have Clear4:=node_clear 35952%num 18066%num 35953%num ltac:(member)(or_intror Clear5).
   have Clear3:=node_clear 35951%num 17133%num 35952%num ltac:(member)(or_intror Clear4).
   have Clear2:=node_clear 35950%num 16207%num 35951%num ltac:(member)(or_intror Clear3).
   have Clear1:=node_clear 35949%num 15276%num 35950%num ltac:(member)(or_intror Clear2).
   have Clear0:=node_clear 35948%num 15269%num 35949%num ltac:(member)(or_intror Clear1).
   exact Clear0.
 - change(is_zero(Store.acc 22919%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false)in Active.
   have Clear17:=node_clear 35965%num 22919%num 35966%num ltac:(member)(or_introl Active).
   have Clear16:=node_clear 35964%num 22838%num 35965%num ltac:(member)(or_intror Clear17).
   have Clear15:=node_clear 35963%num 22754%num 35964%num ltac:(member)(or_intror Clear16).
   have Clear14:=node_clear 35962%num 22654%num 35963%num ltac:(member)(or_intror Clear15).
   have Clear13:=node_clear 35961%num 22568%num 35962%num ltac:(member)(or_intror Clear14).
   have Clear12:=node_clear 35960%num 22472%num 35961%num ltac:(member)(or_intror Clear13).
   have Clear11:=node_clear 35959%num 22386%num 35960%num ltac:(member)(or_intror Clear12).
   have Clear10:=node_clear 35958%num 21070%num 35959%num ltac:(member)(or_intror Clear11).
   have Clear9:=node_clear 35957%num 20870%num 35958%num ltac:(member)(or_intror Clear10).
   have Clear8:=node_clear 35956%num 20863%num 35957%num ltac:(member)(or_intror Clear9).
   have Clear7:=node_clear 35955%num 20856%num 35956%num ltac:(member)(or_intror Clear8).
   have Clear6:=node_clear 35954%num 19917%num 35955%num ltac:(member)(or_intror Clear7).
   have Clear5:=node_clear 35953%num 18992%num 35954%num ltac:(member)(or_intror Clear6).
   have Clear4:=node_clear 35952%num 18066%num 35953%num ltac:(member)(or_intror Clear5).
   have Clear3:=node_clear 35951%num 17133%num 35952%num ltac:(member)(or_intror Clear4).
   have Clear2:=node_clear 35950%num 16207%num 35951%num ltac:(member)(or_intror Clear3).
   have Clear1:=node_clear 35949%num 15276%num 35950%num ltac:(member)(or_intror Clear2).
   have Clear0:=node_clear 35948%num 15269%num 35949%num ltac:(member)(or_intror Clear1).
   exact Clear0.
 - change(is_zero(Store.acc 22838%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false)in Active.
   have Clear16:=node_clear 35964%num 22838%num 35965%num ltac:(member)(or_introl Active).
   have Clear15:=node_clear 35963%num 22754%num 35964%num ltac:(member)(or_intror Clear16).
   have Clear14:=node_clear 35962%num 22654%num 35963%num ltac:(member)(or_intror Clear15).
   have Clear13:=node_clear 35961%num 22568%num 35962%num ltac:(member)(or_intror Clear14).
   have Clear12:=node_clear 35960%num 22472%num 35961%num ltac:(member)(or_intror Clear13).
   have Clear11:=node_clear 35959%num 22386%num 35960%num ltac:(member)(or_intror Clear12).
   have Clear10:=node_clear 35958%num 21070%num 35959%num ltac:(member)(or_intror Clear11).
   have Clear9:=node_clear 35957%num 20870%num 35958%num ltac:(member)(or_intror Clear10).
   have Clear8:=node_clear 35956%num 20863%num 35957%num ltac:(member)(or_intror Clear9).
   have Clear7:=node_clear 35955%num 20856%num 35956%num ltac:(member)(or_intror Clear8).
   have Clear6:=node_clear 35954%num 19917%num 35955%num ltac:(member)(or_intror Clear7).
   have Clear5:=node_clear 35953%num 18992%num 35954%num ltac:(member)(or_intror Clear6).
   have Clear4:=node_clear 35952%num 18066%num 35953%num ltac:(member)(or_intror Clear5).
   have Clear3:=node_clear 35951%num 17133%num 35952%num ltac:(member)(or_intror Clear4).
   have Clear2:=node_clear 35950%num 16207%num 35951%num ltac:(member)(or_intror Clear3).
   have Clear1:=node_clear 35949%num 15276%num 35950%num ltac:(member)(or_intror Clear2).
   have Clear0:=node_clear 35948%num 15269%num 35949%num ltac:(member)(or_intror Clear1).
   exact Clear0.
 - change(is_zero(Store.acc 22754%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false)in Active.
   have Clear15:=node_clear 35963%num 22754%num 35964%num ltac:(member)(or_introl Active).
   have Clear14:=node_clear 35962%num 22654%num 35963%num ltac:(member)(or_intror Clear15).
   have Clear13:=node_clear 35961%num 22568%num 35962%num ltac:(member)(or_intror Clear14).
   have Clear12:=node_clear 35960%num 22472%num 35961%num ltac:(member)(or_intror Clear13).
   have Clear11:=node_clear 35959%num 22386%num 35960%num ltac:(member)(or_intror Clear12).
   have Clear10:=node_clear 35958%num 21070%num 35959%num ltac:(member)(or_intror Clear11).
   have Clear9:=node_clear 35957%num 20870%num 35958%num ltac:(member)(or_intror Clear10).
   have Clear8:=node_clear 35956%num 20863%num 35957%num ltac:(member)(or_intror Clear9).
   have Clear7:=node_clear 35955%num 20856%num 35956%num ltac:(member)(or_intror Clear8).
   have Clear6:=node_clear 35954%num 19917%num 35955%num ltac:(member)(or_intror Clear7).
   have Clear5:=node_clear 35953%num 18992%num 35954%num ltac:(member)(or_intror Clear6).
   have Clear4:=node_clear 35952%num 18066%num 35953%num ltac:(member)(or_intror Clear5).
   have Clear3:=node_clear 35951%num 17133%num 35952%num ltac:(member)(or_intror Clear4).
   have Clear2:=node_clear 35950%num 16207%num 35951%num ltac:(member)(or_intror Clear3).
   have Clear1:=node_clear 35949%num 15276%num 35950%num ltac:(member)(or_intror Clear2).
   have Clear0:=node_clear 35948%num 15269%num 35949%num ltac:(member)(or_intror Clear1).
   exact Clear0.
 - change(is_zero(Store.acc 22654%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false)in Active.
   have Clear14:=node_clear 35962%num 22654%num 35963%num ltac:(member)(or_introl Active).
   have Clear13:=node_clear 35961%num 22568%num 35962%num ltac:(member)(or_intror Clear14).
   have Clear12:=node_clear 35960%num 22472%num 35961%num ltac:(member)(or_intror Clear13).
   have Clear11:=node_clear 35959%num 22386%num 35960%num ltac:(member)(or_intror Clear12).
   have Clear10:=node_clear 35958%num 21070%num 35959%num ltac:(member)(or_intror Clear11).
   have Clear9:=node_clear 35957%num 20870%num 35958%num ltac:(member)(or_intror Clear10).
   have Clear8:=node_clear 35956%num 20863%num 35957%num ltac:(member)(or_intror Clear9).
   have Clear7:=node_clear 35955%num 20856%num 35956%num ltac:(member)(or_intror Clear8).
   have Clear6:=node_clear 35954%num 19917%num 35955%num ltac:(member)(or_intror Clear7).
   have Clear5:=node_clear 35953%num 18992%num 35954%num ltac:(member)(or_intror Clear6).
   have Clear4:=node_clear 35952%num 18066%num 35953%num ltac:(member)(or_intror Clear5).
   have Clear3:=node_clear 35951%num 17133%num 35952%num ltac:(member)(or_intror Clear4).
   have Clear2:=node_clear 35950%num 16207%num 35951%num ltac:(member)(or_intror Clear3).
   have Clear1:=node_clear 35949%num 15276%num 35950%num ltac:(member)(or_intror Clear2).
   have Clear0:=node_clear 35948%num 15269%num 35949%num ltac:(member)(or_intror Clear1).
   exact Clear0.
 - change(is_zero(Store.acc 22568%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false)in Active.
   have Clear13:=node_clear 35961%num 22568%num 35962%num ltac:(member)(or_introl Active).
   have Clear12:=node_clear 35960%num 22472%num 35961%num ltac:(member)(or_intror Clear13).
   have Clear11:=node_clear 35959%num 22386%num 35960%num ltac:(member)(or_intror Clear12).
   have Clear10:=node_clear 35958%num 21070%num 35959%num ltac:(member)(or_intror Clear11).
   have Clear9:=node_clear 35957%num 20870%num 35958%num ltac:(member)(or_intror Clear10).
   have Clear8:=node_clear 35956%num 20863%num 35957%num ltac:(member)(or_intror Clear9).
   have Clear7:=node_clear 35955%num 20856%num 35956%num ltac:(member)(or_intror Clear8).
   have Clear6:=node_clear 35954%num 19917%num 35955%num ltac:(member)(or_intror Clear7).
   have Clear5:=node_clear 35953%num 18992%num 35954%num ltac:(member)(or_intror Clear6).
   have Clear4:=node_clear 35952%num 18066%num 35953%num ltac:(member)(or_intror Clear5).
   have Clear3:=node_clear 35951%num 17133%num 35952%num ltac:(member)(or_intror Clear4).
   have Clear2:=node_clear 35950%num 16207%num 35951%num ltac:(member)(or_intror Clear3).
   have Clear1:=node_clear 35949%num 15276%num 35950%num ltac:(member)(or_intror Clear2).
   have Clear0:=node_clear 35948%num 15269%num 35949%num ltac:(member)(or_intror Clear1).
   exact Clear0.
 - change(is_zero(Store.acc 22472%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false)in Active.
   have Clear12:=node_clear 35960%num 22472%num 35961%num ltac:(member)(or_introl Active).
   have Clear11:=node_clear 35959%num 22386%num 35960%num ltac:(member)(or_intror Clear12).
   have Clear10:=node_clear 35958%num 21070%num 35959%num ltac:(member)(or_intror Clear11).
   have Clear9:=node_clear 35957%num 20870%num 35958%num ltac:(member)(or_intror Clear10).
   have Clear8:=node_clear 35956%num 20863%num 35957%num ltac:(member)(or_intror Clear9).
   have Clear7:=node_clear 35955%num 20856%num 35956%num ltac:(member)(or_intror Clear8).
   have Clear6:=node_clear 35954%num 19917%num 35955%num ltac:(member)(or_intror Clear7).
   have Clear5:=node_clear 35953%num 18992%num 35954%num ltac:(member)(or_intror Clear6).
   have Clear4:=node_clear 35952%num 18066%num 35953%num ltac:(member)(or_intror Clear5).
   have Clear3:=node_clear 35951%num 17133%num 35952%num ltac:(member)(or_intror Clear4).
   have Clear2:=node_clear 35950%num 16207%num 35951%num ltac:(member)(or_intror Clear3).
   have Clear1:=node_clear 35949%num 15276%num 35950%num ltac:(member)(or_intror Clear2).
   have Clear0:=node_clear 35948%num 15269%num 35949%num ltac:(member)(or_intror Clear1).
   exact Clear0.
 - change(is_zero(Store.acc 22386%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false)in Active.
   have Clear11:=node_clear 35959%num 22386%num 35960%num ltac:(member)(or_introl Active).
   have Clear10:=node_clear 35958%num 21070%num 35959%num ltac:(member)(or_intror Clear11).
   have Clear9:=node_clear 35957%num 20870%num 35958%num ltac:(member)(or_intror Clear10).
   have Clear8:=node_clear 35956%num 20863%num 35957%num ltac:(member)(or_intror Clear9).
   have Clear7:=node_clear 35955%num 20856%num 35956%num ltac:(member)(or_intror Clear8).
   have Clear6:=node_clear 35954%num 19917%num 35955%num ltac:(member)(or_intror Clear7).
   have Clear5:=node_clear 35953%num 18992%num 35954%num ltac:(member)(or_intror Clear6).
   have Clear4:=node_clear 35952%num 18066%num 35953%num ltac:(member)(or_intror Clear5).
   have Clear3:=node_clear 35951%num 17133%num 35952%num ltac:(member)(or_intror Clear4).
   have Clear2:=node_clear 35950%num 16207%num 35951%num ltac:(member)(or_intror Clear3).
   have Clear1:=node_clear 35949%num 15276%num 35950%num ltac:(member)(or_intror Clear2).
   have Clear0:=node_clear 35948%num 15269%num 35949%num ltac:(member)(or_intror Clear1).
   exact Clear0.
Qed.
Theorem selected_recognized op:
 is_zero(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 22229%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Active. have Clear:=selected_chain_clear op Active.
 have Gated:=gated_clear 35947%num 9772%num 35948%num ltac:(member)Clear.
 exact(alias_clear 22229%num 35947%num ltac:(member)Gated).
Qed.
End Actual.
Print Assumptions selected_chain_clear.
Print Assumptions selected_recognized.
End ReferenceMRecognition.
