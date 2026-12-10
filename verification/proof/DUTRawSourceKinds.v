From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import DUTRawSourceKindBindings DUTSourceKindTable DUTDecodedInstructionSources DUTRawLUIFlag.
Module DUTRawSourceKinds.
Lemma wire_reference {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source :
 List.In (@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) DUTRawSourceKindBindings.DUTRawSourceKindBindings.connections ->
 List.In (sink,Fuint 1) DUTRawSourceKindBindings.DUTRawSourceKindBindings.typed_fields ->
 Store.acc sink (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc source (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Member Typed. apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
 - apply DUTRawSourceKindBindings.DUTRawSourceKindBindings.statement_pending. apply List.in_or_app. right. exact Member.
 - exact (DUTRawSourceKindBindings.DUTRawSourceKindBindings.field_type view _ _ Typed).
Qed.
Lemma connection_3349 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (3349%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (49911%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have E0:=wire_reference view (3349%num) (46671%num) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.connections; do 0 right; left; reflexivity) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.typed_fields; do 0 right; left; reflexivity).
 have E1:=wire_reference view (46671%num) (48465%num) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.connections; do 1 right; left; reflexivity) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.typed_fields; do 1 right; left; reflexivity).
 have E2:=wire_reference view (48465%num) (49911%num) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.connections; do 2 right; left; reflexivity) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.typed_fields; do 2 right; left; reflexivity).
 rewrite E0 E1 E2 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Lemma connection_3348 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (3348%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (49910%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have E0:=wire_reference view (3348%num) (46670%num) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.connections; do 3 right; left; reflexivity) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.typed_fields; do 3 right; left; reflexivity).
 have E1:=wire_reference view (46670%num) (48464%num) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.connections; do 4 right; left; reflexivity) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.typed_fields; do 4 right; left; reflexivity).
 have E2:=wire_reference view (48464%num) (49910%num) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.connections; do 5 right; left; reflexivity) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.typed_fields; do 5 right; left; reflexivity).
 rewrite E0 E1 E2 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Lemma connection_2921 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (2921%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (48525%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have E0:=wire_reference view (2921%num) (46615%num) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.connections; do 6 right; left; reflexivity) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.typed_fields; do 6 right; left; reflexivity).
 have E1:=wire_reference view (46615%num) (48409%num) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.connections; do 7 right; left; reflexivity) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.typed_fields; do 7 right; left; reflexivity).
 have E2:=wire_reference view (48409%num) (48525%num) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.connections; do 8 right; left; reflexivity) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.typed_fields; do 8 right; left; reflexivity).
 rewrite E0 E1 E2 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Lemma connection_2919 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (2919%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (48524%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have E0:=wire_reference view (2919%num) (46614%num) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.connections; do 9 right; left; reflexivity) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.typed_fields; do 9 right; left; reflexivity).
 have E1:=wire_reference view (46614%num) (48408%num) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.connections; do 10 right; left; reflexivity) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.typed_fields; do 10 right; left; reflexivity).
 have E2:=wire_reference view (48408%num) (48524%num) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.connections; do 11 right; left; reflexivity) ltac:(unfold DUTRawSourceKindBindings.DUTRawSourceKindBindings.typed_fields; do 11 right; left; reflexivity).
 rewrite E0 E1 E2 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Definition input1 second : VarOrder.T := if second then (2921%num) else (3349%num).
Definition input2 second : VarOrder.T := if second then (2919%num) else (3348%num).
Definition kind1 second store := ~~DUTRawLUIFlag.DUTRawLUIFlag.is_lui second store && SourceKindTableSemantics.SourceKindTableSemantics.pc_source (DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag second store).
Definition kind2 second store := SourceKindTableSemantics.SourceKindTableSemantics.immediate_source (DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag second store).
Theorem actual_kinds {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 Store.acc (input1 second) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::kind1 second (ActualRegisterLane.ActualRegisterLane.lane_store view)] /\
 Store.acc (input2 second) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::kind2 second (ActualRegisterLane.ActualRegisterLane.lane_store view)].
Proof.
 have [tag [lui [Bound [Encoding [Lui Outputs]]]]]:=DUTSourceKindTable.DUTSourceKindTable.actual_table view second.
 have Class:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.actual_class_tag view second.
 unfold DUTInstructionReadIndices.DUTInstructionReadIndices.class_tag,DUTRawDecodedIndices.DUTRawDecodedIndices.class_tag in Class.
 rewrite Encoding (@to_nat_from_nat_bounded 4 tag Bound) in Class.
 have ActualLui:=DUTRawLUIFlag.DUTRawLUIFlag.actual_lui view second.
 change (Store.acc (DUTRawLUIFlag.DUTRawLUIFlag.flag second) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::lui]) in Lui.
 rewrite ActualLui in Lui. have LuiEqual:DUTRawLUIFlag.DUTRawLUIFlag.is_lui second (ActualRegisterLane.ActualRegisterLane.lane_store view)=lui by injection Lui.
 have Connect1:Store.acc (input1 second) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (nth (0%num) (SourceKindTableSemantics.SourceKindTableSemantics.outputs second) 1) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { destruct second; [exact (connection_2921 view)|exact (connection_3349 view)]. }
 have Connect2:Store.acc (input2 second) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (nth (0%num) (SourceKindTableSemantics.SourceKindTableSemantics.outputs second) 2) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { destruct second; [exact (connection_2919 view)|exact (connection_3348 view)]. }
 rewrite Connect1 Connect2 (Outputs 1 (erefl true)) (Outputs 2 (erefl true)) Class -LuiEqual.
 split; reflexivity.
Qed.
Print Assumptions actual_kinds.
End DUTRawSourceKinds.
