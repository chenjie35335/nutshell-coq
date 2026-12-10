From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone
 QueuePacketWriteSemantics DUTQueuePredictionWriteBindings.
Module DUTQueuePredictionWritePositions.
Definition declaration_position p := if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (968%num) then 61828 else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (803%num) then 61883 else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (638%num) then 61938 else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (473%num) then 61993 else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (812%num) then 61880 else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (647%num) then 61935 else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (482%num) then 61990 else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (317%num) then 62045 else 0.
Definition drive_position p := if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (968%num) then 64723 else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (803%num) then 64778 else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (638%num) then 64833 else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (473%num) then 64888 else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (812%num) then 64775 else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (647%num) then 64830 else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (482%num) then 64885 else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (317%num) then 64940 else 0.
Definition declaration_location p := if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (968%num) then (483,4) else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (803%num) then (483,59) else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (638%num) then (483,114) else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (473%num) then (484,41) else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (812%num) then (483,56) else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (647%num) then (483,111) else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (482%num) then (484,38) else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (317%num) then (484,93) else (0,0).
Definition drive_location p := if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (968%num) then (505,83) else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (803%num) then (506,10) else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (638%num) then (506,65) else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (473%num) then (506,120) else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (812%num) then (506,7) else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (647%num) then (506,62) else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (482%num) then (506,117) else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (317%num) then (507,44) else (0,0).
Definition lane_declaration p := @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p) (QueuePacketWriteSemantics.QueuePacketWriteSemantics.width p) (60%num)).
Definition lane_statements p : seq LoCircuit.LoCircuit.stmt := [::lane_declaration p; @Sfcnct VarOrder.T (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p) (QueuePacketWriteSemantics.QueuePacketWriteSemantics.driver p)].
Definition lane_locations p := [::declaration_location p;drive_location p].
Definition source_at (pos:nat*nat) := nth (@Sskip VarOrder.T) (segment_source_table pos.1) pos.2.
Definition source_position_valid (pos:nat*nat) := (pos.2 < size (segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree.
Lemma all_actual_ast : map lane_statements DUTQueuePredictionWriteBindings.DUTQueuePredictionWriteBindings.lanes = map (fun p => map source_at (lane_locations p)) DUTQueuePredictionWriteBindings.DUTQueuePredictionWriteBindings.lanes.
Proof. vm_compute. reflexivity. Qed.
Lemma lane_source_positions_valid : all (fun p=>all source_position_valid (lane_locations p)) DUTQueuePredictionWriteBindings.DUTQueuePredictionWriteBindings.lanes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma lane_actual_ast p : List.In p DUTQueuePredictionWriteBindings.DUTQueuePredictionWriteBindings.lanes -> lane_statements p=map source_at (lane_locations p).
Proof.
 intro Member. have Map:=all_actual_ast.
 have Indexed : List.Forall (fun q=>lane_statements q=map source_at (lane_locations q)) DUTQueuePredictionWriteBindings.DUTQueuePredictionWriteBindings.lanes.
 { clear Map. cbn [DUTQueuePredictionWriteBindings.DUTQueuePredictionWriteBindings.lanes]. repeat (apply List.Forall_cons; [vm_compute; reflexivity|]). constructor. }
 exact ((proj1 (List.Forall_forall _ _) Indexed) p Member).
Qed.
Definition position_check position (st:LoCircuit.LoCircuit.stmt) := match st with
 | Sreg reg => all (fun p =>
     if rid reg == QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p then position == declaration_position p else true) DUTQueuePredictionWriteBindings.DUTQueuePredictionWriteBindings.lanes
 | Sfcnct sink _ | Sinvalid sink => all (fun p =>
     if sink == QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p then position == drive_position p else true) DUTQueuePredictionWriteBindings.DUTQueuePredictionWriteBindings.lanes
 | _ => true end.
Fixpoint position_scan offset (ss:seq LoCircuit.LoCircuit.stmt) : bool := match ss with
 | [::] => true
 | st::tail => position_check offset st && position_scan offset.+1 tail end.
Lemma all_lane_positions_certificate : position_scan 0 lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma all_lanes_initial_known_certificate :
 all (fun p => QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p \in nut_initial_known) DUTQueuePredictionWriteBindings.DUTQueuePredictionWriteBindings.lanes = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions all_lane_positions_certificate.
Print Assumptions all_lanes_initial_known_certificate.
End DUTQueuePredictionWritePositions.
