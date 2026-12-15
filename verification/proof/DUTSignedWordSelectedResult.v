From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTDivideZeroResult DUTSignedWordControl DUTDividerRemainderSignRestoration MDUDividerAllOutputMagnitudes.
Module DUTSignedWordSelectedResult.








Ltac member:=cbn[DUTMULResultBindings.DUTMULResultBindings.statements List.In];tauto.
Ltac wide:=apply DUTMULResultFacts.DUTMULResultFacts.type64;cbn[DUTMULResultBindings.DUTMULResultBindings.targets64 List.In];tauto.
Local Opaque TE.vtyp.
Theorem quotient_raw {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 12 ->
 Store.acc 41693%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(low 64(Store.acc 44437%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Function.
 have Selected:=DUTSignedWordControl.DUTSignedWordControl.selected_word view 12 ltac:(cbn[List.In];tauto)Function.
 have Base:=DUTDivideZeroResult.DUTDivideZeroResult.unword_quotient view 12 ltac:(cbn[DUTDivideControl.DUTDivideControl.quotient_tags List.In];tauto)Function.
 by rewrite Selected Base.
Qed.
Theorem unword_remainder {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 14 ->
 Store.acc 44425%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 127 64(Store.acc 44437%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Function.
 have Div:=DUTDivideControl.DUTDivideControl.control_value view 14 44382%num true ltac:(cbn[DUTDivideControl.DUTDivideControl.tags List.In];tauto)Function ltac:(cbn[DUTDivideControl.DUTDivideControl.fields List.In];tauto).
 have Rem:=DUTDivideControl.DUTDivideControl.control_value view 14 44436%num true ltac:(cbn[DUTDivideControl.DUTDivideControl.tags List.In];tauto)Function ltac:(cbn[DUTDivideControl.DUTDivideControl.fields DUTDivideControl.DUTDivideControl.remainder List.In];tauto).
 have ED:=DUTMULResult.DUTMULResult.mux64 view 44425%num 44382%num 44433%num 44432%num true ltac:(member)ltac:(wide)ltac:(wide)Div.
 have ER:=DUTMULResult.DUTMULResult.mux64 view 44433%num 44436%num 44435%num 44434%num true ltac:(member)ltac:(wide)ltac:(wide)Rem.
 have[_ High]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44435%num(@Eprim_unop VarOrder.T(Uextr 127 64)(@Eref VarOrder.T 44437%num))ltac:(apply DUTMULResultBindings.DUTMULResultBindings.pending;member))Logic.eq_refl.
 change(Store.acc 44435%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 127 64(Store.acc 44437%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in High.
 rewrite ED ER High !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ (size_extract 127 64 _)).
Qed.
Theorem remainder_actual {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 14 ->
 Store.acc 41693%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate
 (if is_zero(Store.acc 44505%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 44515%num(ActualRegisterLane.ActualRegisterLane.lane_store view)
 else negB(Store.acc 44515%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Function.
 have Selected:=DUTSignedWordControl.DUTSignedWordControl.selected_word view 14 ltac:(cbn[List.In];tauto)Function.
 rewrite Selected(unword_remainder view Function).
 by rewrite(DUTDividerRemainderSignRestoration.DUTDividerRemainderSignRestoration.raw_remainder view).
Qed.
Print Assumptions quotient_raw.
Print Assumptions remainder_actual.
End DUTSignedWordSelectedResult.
