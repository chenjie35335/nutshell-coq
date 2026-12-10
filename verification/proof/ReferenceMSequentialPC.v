From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceMSequentialPCBindings ReferenceMGuardExclusion ReferenceMInstructionFields RFWriteCone MscratchWriteOwnerZero ReferenceMRecognition ReferenceMException ReferenceMSetPC ReferenceMSequentialPCTypes ReferenceMSetPCFlagType ReferencePCSequentialCandidate.
Module ReferenceMSequentialPC.
Module B:=ReferenceMSequentialPCBindings.ReferenceMSequentialPCBindings.
Module F:=ReferenceMInstructionFields.ReferenceMInstructionFields.
Module G:=ReferenceMGuardExclusion.ReferenceMGuardExclusion.
Module R:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Z:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc.
Ltac member:=cbn[B.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma skip sink guard left right:
 LoFormalExpr.LoFormalExpr.invalid_free (@Emux VarOrder.T (@Eref VarOrder.T guard) left right)=true ->
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)left right))B.statements ->
 is_zero(Store.acc guard(L.lane_store view))=true ->
 is_zero(LoCircuit.LoCircuit.value right(L.lane_store view)(V.view_types view))=true ->
 is_zero(Store.acc sink(L.lane_store view))=true.
Proof.
 move=>Free Member Guard Zero.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (B.actual_node view _ _ Member)Free.
 rewrite P.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite P.value_ref Guard in Value.
 rewrite Value. apply Z.zero_fit.
 destruct(LoFirrtl.type_of_fexpr left(V.view_types view));
 destruct(LoFirrtl.type_of_fexpr right(V.view_types view));try reflexivity.
 - exact(Z.zero_zext _ _ Zero).
 - exact(Z.zero_sext _ _ Zero).
Qed.
Lemma gated_clear sink valid source:
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T valid)(@Eref VarOrder.T source)(@Econst VarOrder.T(Fuint 1)[::false])))B.statements ->
 is_zero(Store.acc source(L.lane_store view))=true ->is_zero(Store.acc sink(L.lane_store view))=true.
Proof.
 move=>Member Zero.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (B.actual_node view _ _ Member)Logic.eq_refl.
 rewrite P.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite !P.value_ref P.value_literal in Value.
 rewrite Value. apply Z.zero_fit.
 destruct(TE.vtyp source(V.view_types view));try reflexivity.
 case:(is_zero(Store.acc valid(L.lane_store view))).
 - apply Z.zero_zext. reflexivity.
 - exact(Z.zero_zext _ _ Zero).
Qed.
Lemma alias_clear sink source:
 List.In(@Snode VarOrder.T sink(@Eref VarOrder.T source))B.statements ->
 is_zero(Store.acc source(L.lane_store view))=true ->is_zero(Store.acc sink(L.lane_store view))=true.
Proof.
 move=>Member Zero.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (B.actual_node view _ _ Member)Logic.eq_refl.
 rewrite P.value_ref in Value. rewrite Value. exact(Z.zero_fit _ _ Zero).
Qed.
Theorem selected_control_clear op:
 is_zero(Store.acc(F.guard op)(L.lane_store view))=false ->
 is_zero(Store.acc 14810%num(L.lane_store view))=true /\
 is_zero(Store.acc 15246%num(L.lane_store view))=true.
Proof.
 move=>Active.
 have Recognized:=ReferenceMRecognition.ReferenceMRecognition.selected_recognized view op Active.
 have Exception:=ReferenceMException.ReferenceMException.selected_exception_clear view op Active.
 have SetPC:=ReferenceMSetPC.ReferenceMSetPC.selected_setpc_clear view op Active.
 have Clear22227:=skip 22227%num 22229%num (@Econst VarOrder.T(Fuint 1)[::true]) (@Eref VarOrder.T 22228%num) Logic.eq_refl ltac:(member) Recognized ltac:(rewrite P.value_ref;exact Exception).
 have Clear22226:=gated_clear 22226%num 9772%num 22227%num ltac:(member) Clear22227.
 have Clear14810:=alias_clear 14810%num 22226%num ltac:(member) Clear22226.
 have Clear15248:=skip 15248%num 14810%num (@Eref VarOrder.T 15250%num) (@Eref VarOrder.T 15249%num) Logic.eq_refl ltac:(member) Clear14810 ltac:(rewrite P.value_ref;exact SetPC).
 have Clear15247:=gated_clear 15247%num 9772%num 15248%num ltac:(member) Clear15248.
 have Clear15246:=alias_clear 15246%num 15247%num ltac:(member) Clear15247.
 exact(conj Clear14810 Clear15246).
Qed.
Theorem selected_setpc_value op:
 is_zero(Store.acc(F.guard op)(L.lane_store view))=false ->
 Store.acc 15246%num(L.lane_store view)=[::false].
Proof.
 move=>Active. have [_ Zero]:=selected_control_clear op Active.
 have Typ:=ReferenceMSetPCFlagType.ReferenceMSetPCFlagType.actual_type view.
 have [Q E]:=P.node_legacy choices phase[::]_ _ _ _ (B.actual_node view 15246%num _ ltac:(member))Logic.eq_refl.
 rewrite <-Q in E. rewrite Typ in E.
 have Width:size(Store.acc 15246%num(L.lane_store view))= 1 by rewrite E P.fit_uint_low size_low.
 case Word:(Store.acc 15246%num(L.lane_store view))=>[|bit tail]in Zero Width |- *;first discriminate Width.
 destruct tail as[|x xs];last discriminate Width.
 destruct bit;first discriminate Zero;reflexivity.
Qed.
Theorem selected_sequential_pc op:
 is_zero(Store.acc(F.guard op)(L.lane_store view))=false ->
 low 64(Store.acc 14719%num(L.lane_store view))=Store.acc 15240%num(L.lane_store view).
Proof.
 move=>Active.
 have [Clear _]:=selected_control_clear op Active.
 have FalseFlag:=selected_setpc_value op Active.
 have TFlag:=ReferenceMSetPCFlagType.ReferenceMSetPCFlagType.actual_type view.
 have [_ Flag]:=P.node_legacy choices phase[::]_ _ _ _ (B.actual_node view 15241%num _ ltac:(member))Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !P.value_ref P.value_literal in Flag.
 cbn[LoFirrtl.type_of_fexpr]in Flag. rewrite TFlag FalseFlag in Flag.
 have FlagTrue:Store.acc 15241%num(L.lane_store view)=[::true]by exact Flag.
 have T15240:=ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.actual_types _ _ ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.flow64 view 15240%num ltac:(by left).
 have T15239:=ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.actual_types _ _ ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.flow64 view 15239%num ltac:(right;left;reflexivity).
 have T14811:=ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.actual_types _ _ ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.flow64 view 14811%num ltac:(right;right;left;reflexivity).
 have T14812:=ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.actual_types _ _ ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.flow66 view 14812%num ltac:(by left).
 have Width:size(Store.acc 15240%num(L.lane_store view))=64.
 { rewrite ReferencePCSequentialCandidate.ReferencePCSequentialCandidate.actual_sequential_candidate size_low. reflexivity. }
 have [_ Candidate]:=P.node_legacy choices phase[::]_ _ _ _ (B.actual_node view 14811%num _ ltac:(member))Logic.eq_refl.
 rewrite P.value_mux !P.value_ref in Candidate. cbn[LoFirrtl.type_of_fexpr]in Candidate.
 rewrite T15240 T15239 FlagTrue in Candidate.
 rewrite zext0 in Candidate.
 change(Store.acc 14811%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 15240%num(L.lane_store view)))in Candidate.
 rewrite(P.fit_at_width _ _ Width)in Candidate.
 have [_ Root]:=P.node_legacy choices phase[::]_ _ _ _ (B.actual_node view 14719%num _ ltac:(member))Logic.eq_refl.
 rewrite P.value_mux !P.value_ref in Root. cbn[LoFirrtl.type_of_fexpr]in Root.
 rewrite T14812 T14811 Clear in Root.
 change(Store.acc 14719%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 66)(zext 2(Store.acc 14811%num(L.lane_store view))))in Root.
 rewrite Root Candidate P.fit_uint_low (low_low _ (Logic.eq_refl true:64<=66)).
 by rewrite -{1}Width low_zext.
Qed.
End Actual.
Print Assumptions selected_control_clear.
Print Assumptions selected_sequential_pc.
End ReferenceMSequentialPC.
