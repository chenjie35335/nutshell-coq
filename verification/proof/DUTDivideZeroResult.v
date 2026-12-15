From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTDivideControl DUTDividerZeroRaw DUTMULResult DUTMULResultFacts DUTMULResultTypes MDUWordResult Word32SignExtensionFacts ParameterizedRFTransitionCone.
Module DUTDivideZeroResult.







Local Opaque TE.vtyp LoCircuit.LoCircuit.fit.
Ltac member:=cbn[DUTMULResultBindings.DUTMULResultBindings.statements List.In];tauto.
Ltac wide:=apply DUTMULResultFacts.DUTMULResultFacts.type64;cbn[DUTMULResultBindings.DUTMULResultBindings.targets64 List.In];tauto.
Lemma word_ones:Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(ones 64)=ones 64.
Proof. vm_compute. reflexivity. Qed.
Theorem unword_quotient {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)tag:
 List.In tag DUTDivideControl.DUTDivideControl.quotient_tags ->Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 tag ->
 Store.acc 44425%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=low 64(Store.acc 44437%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Member Function. have[Selected Rem]:=DUTDivideControl.DUTDivideControl.quotient_tag tag Member.
 have Div:=DUTDivideControl.DUTDivideControl.control_value view tag 44382%num true Selected Function ltac:(cbn[DUTDivideControl.DUTDivideControl.fields List.In];tauto).
 have Remainder:=DUTDivideControl.DUTDivideControl.control_value view tag 44436%num false Selected Function ltac:(rewrite -Rem;cbn[DUTDivideControl.DUTDivideControl.fields List.In];tauto).
 have ED:=DUTMULResult.DUTMULResult.mux64 view 44425%num 44382%num 44433%num 44432%num true ltac:(member)ltac:(wide)ltac:(wide)Div.
 have ER:=DUTMULResult.DUTMULResult.mux64 view 44433%num 44436%num 44435%num 44434%num false ltac:(member)ltac:(wide)ltac:(wide)Remainder.
 have[_ Low]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44434%num(@Eprim_unop VarOrder.T(Uextr 63 0)(@Eref VarOrder.T 44437%num))ltac:(apply DUTMULResultBindings.DUTMULResultBindings.pending;member))Logic.eq_refl.
 change(Store.acc 44434%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 44437%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Low.
 rewrite ED ER Low !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -(@low_as_extract 64 _ Logic.eq_refl).
 by rewrite !(low_low _ (leqnn 64)).
Qed.
Theorem from_raw_quotient {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)tag:
 List.In tag DUTDivideControl.DUTDivideControl.quotient_tags ->Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 tag ->
 low 64(Store.acc 44437%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=ones 64 ->Store.acc 41693%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=ones 64.
Proof.
 move=>Member Function Raw.
 have Base:=unword_quotient view tag Member Function. rewrite Raw in Base.
 have[Selected _]:=DUTDivideControl.DUTDivideControl.quotient_tag tag Member.
 have Word:=DUTDivideControl.DUTDivideControl.control_value view tag 44427%num(DUTDivideControl.DUTDivideControl.word tag)Selected Function ltac:(cbn[DUTDivideControl.DUTDivideControl.fields List.In];tauto).
 case W:(DUTDivideControl.DUTDivideControl.word tag)in Word.
 - by rewrite(MDUWordResult.MDUWordResult.selected_word view Word)Base word_ones.
 - have Mux:=DUTMULResult.DUTMULResult.mux64 view 44406%num 44427%num 44426%num 44425%num false ltac:(member)ltac:(wide)ltac:(wide)Word.
   have Typ:=DUTMULResultTypes.DUTMULResultTypes.field_type view 41693%num(Fuint 64)ltac:(cbn[DUTMULResultTypes.DUTMULResultTypes.typed_fields List.In];tauto).
   have Out:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41693%num 44406%num 64 ltac:(apply DUTMULResultBindings.DUTMULResultBindings.pending;member)Typ.
   rewrite Out Mux Base ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ (size_ones 64)).
Qed.
Theorem actual_zero_division choices k states tokens stores current previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req tag:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->
 MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req=0%Z ->
 is_zero(Store.acc 44420%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 List.In tag DUTDivideControl.DUTDivideControl.quotient_tags ->Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 tag ->
 Store.acc 41693%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=ones 64.
Proof.
 move=>Ghost Current Zero Output Member Function.
 apply(from_raw_quotient view tag Member Function).
 exact(DUTDividerZeroRaw.DUTDividerZeroRaw.actual_quotient choices k states tokens stores current previous inputs view req Ghost Current Zero Output).
Qed.
Print Assumptions unword_quotient.
Print Assumptions from_raw_quotient.
Print Assumptions actual_zero_division.
End DUTDivideZeroResult.
