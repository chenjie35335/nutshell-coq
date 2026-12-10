From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalExpr.
From NutProof Require DUTDivideZeroResult MDUDividerUnsignedCapture MDUDividerReceiptInvariant.
Module DUTDIVUSelectedResult.
Module B:=DUTMULResultBindings.DUTMULResultBindings.
Module F:=DUTMULResultFacts.DUTMULResultFacts.
Module C:=DUTDivideControl.DUTDivideControl.
Module G:=MDUDividerRequestGhost.MDUDividerRequestGhost.
Module A:=MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Ltac member:=cbn[B.statements List.In];tauto.
Ltac wide:=apply F.type64;cbn[B.targets64 List.In];tauto.
Local Opaque TE.vtyp.
Theorem raw_result {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 41547%num(L.lane_store view)=from_nat 7 5 ->
 Store.acc 41693%num(L.lane_store view)=low 64(Store.acc 44437%num(L.lane_store view)).
Proof.
 move=>Function.
 have Base:=DUTDivideZeroResult.DUTDivideZeroResult.unword_quotient view 5 ltac:(cbn[C.quotient_tags List.In];tauto)Function.
 have Word:=C.control_value view 5 44427%num false ltac:(cbn[C.tags List.In];tauto)Function ltac:(cbn[C.fields C.word List.In];tauto).
 have Mux:=DUTMULResult.DUTMULResult.mux64 view 44406%num 44427%num 44426%num 44425%num false ltac:(member)ltac:(wide)ltac:(wide)Word.
 have Typ:=DUTMULResultTypes.DUTMULResultTypes.field_type view 41693%num(Fuint 64)ltac:(cbn[DUTMULResultTypes.DUTMULResultTypes.typed_fields List.In];tauto).
 have Out:=L.lane_reference_connection view 41693%num 44406%num 64 ltac:(apply B.pending;member)Typ.
 rewrite Out Mux Base !P.fit_uint_low.
 by rewrite !(low_low _ (leqnn 64)).
Qed.
Theorem same_receipt_result choices k states tokens stores current previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 G.history choices k states tokens stores current ->current=Some req ->
 Store.acc 41547%num(L.lane_store view)=from_nat 7 5 ->
 Store.acc 41693%num(L.lane_store view)=Store.acc 44518%num(L.lane_store view).
Proof.
 move=>Ghost Current Function.
 have[_[QSign Rest]]:=MDUDividerUnsignedCapture.MDUDividerUnsignedCapture.same_receipt_unsigned choices k states tokens stores current previous inputs view req 5 Ghost Current ltac:(cbn[List.In];tauto)Function.
 rewrite(raw_result view Function).
 exact(DUTDividerOutputFacts.DUTDividerOutputFacts.raw_quotient view QSign).
Qed.
Theorem actual_nonzero_value choices k states tokens stores current previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 G.history choices k states tokens stores current ->current=Some req ->
 Store.acc 41547%num(L.lane_store view)=from_nat 7 5 ->(0<A.divisor req)%Z ->
 is_zero(Store.acc 44420%num(L.lane_store view))=false ->
 to_Zpos(Store.acc 41693%num(L.lane_store view))=(A.dividend req/A.divisor req)%Z.
Proof.
 move=>Ghost Current Function Positive Output.
 rewrite(same_receipt_result choices k states tokens stores current previous inputs view req Ghost Current Function).
 exact(proj1(MDUDividerReceiptInvariant.MDUDividerReceiptInvariant.output_magnitudes choices k states tokens stores current previous inputs view req Ghost Current Positive Output)).
Qed.
Print Assumptions raw_result.
Print Assumptions same_receipt_result.
Print Assumptions actual_nonzero_value.
End DUTDIVUSelectedResult.
