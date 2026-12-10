From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane CSRExceptionIssueAliasesBindings CSRExceptionQueueIssueBindings CSRExceptionQueueSelectionBindings.
From NutProof Require CSRExceptionEXField00Types CSRExceptionEXField01Types CSRExceptionEXField02Types CSRExceptionEXField03Types CSRExceptionEXField04Types CSRExceptionEXField05Types CSRExceptionEXField06Types CSRExceptionEXField07Types CSRExceptionEXField08Types CSRExceptionEXField09Types CSRExceptionEXField10Types CSRExceptionEXField11Types CSRExceptionEXField12Types CSRExceptionEXField13Types CSRExceptionEXField14Types CSRExceptionEXField15Types.
Module CSRExceptionIssueAliases.
Definition source field : VarOrder.T := nth (8357%num) [::(8357%num);(8358%num);(8359%num);(8360%num);(8361%num);(8362%num);(8363%num);(8364%num);(8365%num);(8366%num);(8367%num);(8368%num);(8369%num);(8370%num);(8371%num);(8372%num)] field.
Theorem actual_alias {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) field : field < 16 ->
 Store.acc (source field)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc (CSRExceptionQueueIssueBindings.CSRExceptionQueueIssueBindings.issue field)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct field as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|field]]]]]]]]]]]]]]]]; intro Bound; try discriminate Bound; cbn [source CSRExceptionQueueIssueBindings.CSRExceptionQueueIssueBindings.issue nth].
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.pending. unfold CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.statements;do 0 right;left;reflexivity.
   + exact (CSRExceptionEXField00Types.CSRExceptionEXField00Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.pending. unfold CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.statements;do 1 right;left;reflexivity.
   + exact (CSRExceptionEXField01Types.CSRExceptionEXField01Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.pending. unfold CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.statements;do 2 right;left;reflexivity.
   + exact (CSRExceptionEXField02Types.CSRExceptionEXField02Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.pending. unfold CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.statements;do 3 right;left;reflexivity.
   + exact (CSRExceptionEXField03Types.CSRExceptionEXField03Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.pending. unfold CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.statements;do 4 right;left;reflexivity.
   + exact (CSRExceptionEXField04Types.CSRExceptionEXField04Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.pending. unfold CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.statements;do 5 right;left;reflexivity.
   + exact (CSRExceptionEXField05Types.CSRExceptionEXField05Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.pending. unfold CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.statements;do 6 right;left;reflexivity.
   + exact (CSRExceptionEXField06Types.CSRExceptionEXField06Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.pending. unfold CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.statements;do 7 right;left;reflexivity.
   + exact (CSRExceptionEXField07Types.CSRExceptionEXField07Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.pending. unfold CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.statements;do 8 right;left;reflexivity.
   + exact (CSRExceptionEXField08Types.CSRExceptionEXField08Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.pending. unfold CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.statements;do 9 right;left;reflexivity.
   + exact (CSRExceptionEXField09Types.CSRExceptionEXField09Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.pending. unfold CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.statements;do 10 right;left;reflexivity.
   + exact (CSRExceptionEXField10Types.CSRExceptionEXField10Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.pending. unfold CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.statements;do 11 right;left;reflexivity.
   + exact (CSRExceptionEXField11Types.CSRExceptionEXField11Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.pending. unfold CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.statements;do 12 right;left;reflexivity.
   + exact (CSRExceptionEXField12Types.CSRExceptionEXField12Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.pending. unfold CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.statements;do 13 right;left;reflexivity.
   + exact (CSRExceptionEXField13Types.CSRExceptionEXField13Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.pending. unfold CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.statements;do 14 right;left;reflexivity.
   + exact (CSRExceptionEXField14Types.CSRExceptionEXField14Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
 - apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   + apply CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.pending. unfold CSRExceptionIssueAliasesBindings.CSRExceptionIssueAliasesBindings.statements;do 15 right;left;reflexivity.
   + exact (CSRExceptionEXField15Types.CSRExceptionEXField15Types.wire_type choices phase previous inputs states view _ _ (or_intror (or_introl (erefl _)))).
Qed.
Print Assumptions actual_alias.
End CSRExceptionIssueAliases.
