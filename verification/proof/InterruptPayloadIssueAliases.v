(* Metadata bundle: fields0..11 are real intrVec11..0; fields12..15 retain exceptionVec3..0 as unused spare lanes. Transport uses the original SAME queue origin/EXFunctionHistory, never a new alignment map. *)
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane InterruptPayloadIssueAliasesBindings InterruptPayloadQueueIssueBindings InterruptPayloadQueueSelectionBindings.
From NutProof Require InterruptPayloadEXField00Types InterruptPayloadEXField01Types InterruptPayloadEXField02Types InterruptPayloadEXField03Types InterruptPayloadEXField04Types InterruptPayloadEXField05Types InterruptPayloadEXField06Types InterruptPayloadEXField07Types InterruptPayloadEXField08Types InterruptPayloadEXField09Types InterruptPayloadEXField10Types InterruptPayloadEXField11Types InterruptPayloadEXField12Types InterruptPayloadEXField13Types InterruptPayloadEXField14Types InterruptPayloadEXField15Types.
Module InterruptPayloadIssueAliases.
Definition source field : VarOrder.T := nth (8345%num) [::(8345%num);(8346%num);(8347%num);(8348%num);(8349%num);(8350%num);(8351%num);(8352%num);(8353%num);(8354%num);(8355%num);(8356%num);(8369%num);(8370%num);(8371%num);(8372%num)] field.
Theorem actual_alias {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) field : field < 16 ->
 Store.acc (source field)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc (InterruptPayloadQueueIssueBindings.InterruptPayloadQueueIssueBindings.issue field)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct field as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|field]]]]]]]]]]]]]]]]; intro Bound; try discriminate Bound; cbn [source InterruptPayloadQueueIssueBindings.InterruptPayloadQueueIssueBindings.issue nth].
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.pending. unfold InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.statements;do 0 right;left;reflexivity.
   + exact (InterruptPayloadEXField00Types.InterruptPayloadEXField00Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.pending. unfold InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.statements;do 1 right;left;reflexivity.
   + exact (InterruptPayloadEXField01Types.InterruptPayloadEXField01Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.pending. unfold InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.statements;do 2 right;left;reflexivity.
   + exact (InterruptPayloadEXField02Types.InterruptPayloadEXField02Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.pending. unfold InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.statements;do 3 right;left;reflexivity.
   + exact (InterruptPayloadEXField03Types.InterruptPayloadEXField03Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.pending. unfold InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.statements;do 4 right;left;reflexivity.
   + exact (InterruptPayloadEXField04Types.InterruptPayloadEXField04Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.pending. unfold InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.statements;do 5 right;left;reflexivity.
   + exact (InterruptPayloadEXField05Types.InterruptPayloadEXField05Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.pending. unfold InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.statements;do 6 right;left;reflexivity.
   + exact (InterruptPayloadEXField06Types.InterruptPayloadEXField06Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.pending. unfold InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.statements;do 7 right;left;reflexivity.
   + exact (InterruptPayloadEXField07Types.InterruptPayloadEXField07Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.pending. unfold InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.statements;do 8 right;left;reflexivity.
   + exact (InterruptPayloadEXField08Types.InterruptPayloadEXField08Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.pending. unfold InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.statements;do 9 right;left;reflexivity.
   + exact (InterruptPayloadEXField09Types.InterruptPayloadEXField09Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.pending. unfold InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.statements;do 10 right;left;reflexivity.
   + exact (InterruptPayloadEXField10Types.InterruptPayloadEXField10Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.pending. unfold InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.statements;do 11 right;left;reflexivity.
   + exact (InterruptPayloadEXField11Types.InterruptPayloadEXField11Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.pending. unfold InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.statements;do 12 right;left;reflexivity.
   + exact (InterruptPayloadEXField12Types.InterruptPayloadEXField12Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.pending. unfold InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.statements;do 13 right;left;reflexivity.
   + exact (InterruptPayloadEXField13Types.InterruptPayloadEXField13Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.pending. unfold InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.statements;do 14 right;left;reflexivity.
   + exact (InterruptPayloadEXField14Types.InterruptPayloadEXField14Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.pending. unfold InterruptPayloadIssueAliasesBindings.InterruptPayloadIssueAliasesBindings.statements;do 15 right;left;reflexivity.
   + exact (InterruptPayloadEXField15Types.InterruptPayloadEXField15Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
Qed.
Print Assumptions actual_alias.
End InterruptPayloadIssueAliases.
