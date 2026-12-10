From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Word32SignExtensionCone Word32SignExtensionFacts MDUWordResultBindings DUTMULResult DUTMULResultFacts.
Module MDUWordResult.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module B:=MDUWordResultBindings.MDUWordResultBindings.
Module F:=DUTMULResultFacts.DUTMULResultFacts.
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Ltac wide:=apply F.type64;cbn[DUTMULResultBindings.DUTMULResultBindings.targets64 List.In];tauto.
Theorem actual_word_value {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc 44426%num(L.lane_store view)=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc 44425%num(L.lane_store view)).
Proof.
 apply(proj2(Word32SignExtensionCone.Word32SignExtensionCone.value choices phase[::](V.view_types view)(L.lane_store view)44425%num 44428%num 44431%num 44430%num 44429%num 44426%num ltac:(wide)
 (V.view_nodes view 44428%num _ ltac:(member))(V.view_nodes view 44431%num _ ltac:(member))(V.view_nodes view 44430%num _ ltac:(member))(V.view_nodes view 44429%num _ ltac:(member))(V.view_nodes view 44426%num _ ltac:(member)))).
Qed.
Theorem selected_word {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc 44427%num(L.lane_store view)=[::true] ->
 Store.acc 41693%num(L.lane_store view)=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc 44425%num(L.lane_store view)).
Proof.
 move=>Selected.
 have Mux:=DUTMULResult.DUTMULResult.mux64 view 44406%num 44427%num 44426%num 44425%num true ltac:(cbn[DUTMULResultBindings.DUTMULResultBindings.statements List.In];tauto)ltac:(wide)ltac:(wide)Selected.
 have Typ:=DUTMULResultTypes.DUTMULResultTypes.field_type view 41693%num(Fuint 64)ltac:(cbn[DUTMULResultTypes.DUTMULResultTypes.typed_fields List.In];tauto).
 have Out:=L.lane_reference_connection view 41693%num 44406%num 64 ltac:(apply DUTMULResultBindings.DUTMULResultBindings.pending;cbn[DUTMULResultBindings.DUTMULResultBindings.statements List.In];tauto)Typ.
 rewrite Out Mux ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent actual_word_value.
 apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width.
 rewrite /Word32SignExtensionFacts.Word32SignExtensionFacts.calculate size_sext size_low. reflexivity.
Qed.
Print Assumptions actual_word_value.
Print Assumptions selected_word.
End MDUWordResult.
