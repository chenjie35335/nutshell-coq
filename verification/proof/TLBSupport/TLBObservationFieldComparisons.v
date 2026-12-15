From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane.
From NutTLB Require Import TLBObservationBindings TLBObservationTypes TLBObservationActualNode.
Module TLBObservationFieldComparisons.
Section Edge.
Context {choices phase previous inputs states}
 (view : ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma assertion86_comparison :
 Store.acc 8842%num (ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq 7 false ->
 Store.acc 8793%num (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true].
Proof.
 intro Zero.
 apply (TLBObservationActualNode.TLBObservationActualNode.comparison_at_actual_edge
   view 8842%num 8793%num 7).
 - right; left; reflexivity.
 - change (List.In lo_module_0_stmt_55291 TLBObservationBindings.TLBObservationBindings.statements).
   cbn [TLBObservationBindings.TLBObservationBindings.statements List.In]. tauto.
 - apply (TLBObservationTypes.TLBObservationTypes.actual_type view).
   cbn [TLBObservationTypes.TLBObservationTypes.fields List.In]. tauto.
 - exact Zero.
Qed.
Lemma assertion87_comparison :
 Store.acc 8844%num (ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq 64 false ->
 Store.acc 8795%num (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true].
Proof.
 intro Zero.
 apply (TLBObservationActualNode.TLBObservationActualNode.comparison_at_actual_edge
   view 8844%num 8795%num 64).
 - right; right; reflexivity.
 - change (List.In lo_module_0_stmt_55286 TLBObservationBindings.TLBObservationBindings.statements).
   cbn [TLBObservationBindings.TLBObservationBindings.statements List.In]. tauto.
 - apply (TLBObservationTypes.TLBObservationTypes.actual_type view).
   cbn [TLBObservationTypes.TLBObservationTypes.fields List.In]. tauto.
 - exact Zero.
Qed.
Lemma assertion88_comparison :
 Store.acc 8846%num (ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq 64 false ->
 Store.acc 8797%num (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true].
Proof.
 intro Zero.
 apply (TLBObservationActualNode.TLBObservationActualNode.comparison_at_actual_edge
   view 8846%num 8797%num 64).
 - right; right; reflexivity.
 - change (List.In lo_module_0_stmt_55281 TLBObservationBindings.TLBObservationBindings.statements).
   cbn [TLBObservationBindings.TLBObservationBindings.statements List.In]. tauto.
 - apply (TLBObservationTypes.TLBObservationTypes.actual_type view).
   cbn [TLBObservationTypes.TLBObservationTypes.fields List.In]. tauto.
 - exact Zero.
Qed.
Lemma assertion89_comparison :
 Store.acc 8848%num (ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq 1 false ->
 Store.acc 8799%num (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true].
Proof.
 intro Zero.
 apply (TLBObservationActualNode.TLBObservationActualNode.comparison_at_actual_edge
   view 8848%num 8799%num 1).
 - left; reflexivity.
 - change (List.In lo_module_0_stmt_55276 TLBObservationBindings.TLBObservationBindings.statements).
   cbn [TLBObservationBindings.TLBObservationBindings.statements List.In]. tauto.
 - apply (TLBObservationTypes.TLBObservationTypes.actual_type view).
   cbn [TLBObservationTypes.TLBObservationTypes.fields List.In]. tauto.
 - exact Zero.
Qed.
Lemma assertion90_comparison :
 Store.acc 8850%num (ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq 7 false ->
 Store.acc 8801%num (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true].
Proof.
 intro Zero.
 apply (TLBObservationActualNode.TLBObservationActualNode.comparison_at_actual_edge
   view 8850%num 8801%num 7).
 - right; left; reflexivity.
 - change (List.In lo_module_0_stmt_55271 TLBObservationBindings.TLBObservationBindings.statements).
   cbn [TLBObservationBindings.TLBObservationBindings.statements List.In]. tauto.
 - apply (TLBObservationTypes.TLBObservationTypes.actual_type view).
   cbn [TLBObservationTypes.TLBObservationTypes.fields List.In]. tauto.
 - exact Zero.
Qed.
Lemma assertion91_comparison :
 Store.acc 8852%num (ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq 64 false ->
 Store.acc 8803%num (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true].
Proof.
 intro Zero.
 apply (TLBObservationActualNode.TLBObservationActualNode.comparison_at_actual_edge
   view 8852%num 8803%num 64).
 - right; right; reflexivity.
 - change (List.In lo_module_0_stmt_55266 TLBObservationBindings.TLBObservationBindings.statements).
   cbn [TLBObservationBindings.TLBObservationBindings.statements List.In]. tauto.
 - apply (TLBObservationTypes.TLBObservationTypes.actual_type view).
   cbn [TLBObservationTypes.TLBObservationTypes.fields List.In]. tauto.
 - exact Zero.
Qed.
Lemma assertion92_comparison :
 Store.acc 8854%num (ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq 64 false ->
 Store.acc 8805%num (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true].
Proof.
 intro Zero.
 apply (TLBObservationActualNode.TLBObservationActualNode.comparison_at_actual_edge
   view 8854%num 8805%num 64).
 - right; right; reflexivity.
 - change (List.In lo_module_0_stmt_55261 TLBObservationBindings.TLBObservationBindings.statements).
   cbn [TLBObservationBindings.TLBObservationBindings.statements List.In]. tauto.
 - apply (TLBObservationTypes.TLBObservationTypes.actual_type view).
   cbn [TLBObservationTypes.TLBObservationTypes.fields List.In]. tauto.
 - exact Zero.
Qed.
Lemma assertion93_comparison :
 Store.acc 8856%num (ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq 1 false ->
 Store.acc 8807%num (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true].
Proof.
 intro Zero.
 apply (TLBObservationActualNode.TLBObservationActualNode.comparison_at_actual_edge
   view 8856%num 8807%num 1).
 - left; reflexivity.
 - change (List.In lo_module_0_stmt_55256 TLBObservationBindings.TLBObservationBindings.statements).
   cbn [TLBObservationBindings.TLBObservationBindings.statements List.In]. tauto.
 - apply (TLBObservationTypes.TLBObservationTypes.actual_type view).
   cbn [TLBObservationTypes.TLBObservationTypes.fields List.In]. tauto.
 - exact Zero.
Qed.
Lemma assertion95_comparison :
 Store.acc 8860%num (ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq 64 false ->
 Store.acc 8811%num (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true].
Proof.
 intro Zero.
 apply (TLBObservationActualNode.TLBObservationActualNode.comparison_at_actual_edge
   view 8860%num 8811%num 64).
 - right; right; reflexivity.
 - change (List.In lo_module_0_stmt_55246 TLBObservationBindings.TLBObservationBindings.statements).
   cbn [TLBObservationBindings.TLBObservationBindings.statements List.In]. tauto.
 - apply (TLBObservationTypes.TLBObservationTypes.actual_type view).
   cbn [TLBObservationTypes.TLBObservationTypes.fields List.In]. tauto.
 - exact Zero.
Qed.
Lemma assertion96_comparison :
 Store.acc 8862%num (ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq 64 false ->
 Store.acc 8813%num (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true].
Proof.
 intro Zero.
 apply (TLBObservationActualNode.TLBObservationActualNode.comparison_at_actual_edge
   view 8862%num 8813%num 64).
 - right; right; reflexivity.
 - change (List.In lo_module_0_stmt_55241 TLBObservationBindings.TLBObservationBindings.statements).
   cbn [TLBObservationBindings.TLBObservationBindings.statements List.In]. tauto.
 - apply (TLBObservationTypes.TLBObservationTypes.actual_type view).
   cbn [TLBObservationTypes.TLBObservationTypes.fields List.In]. tauto.
 - exact Zero.
Qed.
Lemma assertion97_comparison :
 Store.acc 8864%num (ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq 1 false ->
 Store.acc 8815%num (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true].
Proof.
 intro Zero.
 apply (TLBObservationActualNode.TLBObservationActualNode.comparison_at_actual_edge
   view 8864%num 8815%num 1).
 - left; reflexivity.
 - change (List.In lo_module_0_stmt_55236 TLBObservationBindings.TLBObservationBindings.statements).
   cbn [TLBObservationBindings.TLBObservationBindings.statements List.In]. tauto.
 - apply (TLBObservationTypes.TLBObservationTypes.actual_type view).
   cbn [TLBObservationTypes.TLBObservationTypes.fields List.In]. tauto.
 - exact Zero.
Qed.
End Edge.
End TLBObservationFieldComparisons.
