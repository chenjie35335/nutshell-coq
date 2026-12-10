From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone
 QueuePacketWriteSemantics DUTQueueFunctionWriteBindings.
Module DUTQueueFunctionWritePositions.
Definition declaration_position p := if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (848%num) then 61868 else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (683%num) then 61923 else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (518%num) then 61978 else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (353%num) then 62033 else 0.
Definition drive_position p := if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (848%num) then 64763 else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (683%num) then 64818 else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (518%num) then 64873 else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (353%num) then 64928 else 0.
Definition declaration_location p := if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (848%num) then (483,44) else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (683%num) then (483,99) else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (518%num) then (484,26) else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (353%num) then (484,81) else (0,0).
Definition drive_location p := if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (848%num) then (505,123) else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (683%num) then (506,50) else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (518%num) then (506,105) else if QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p == (353%num) then (507,32) else (0,0).
Definition lane_declaration p := @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p) (QueuePacketWriteSemantics.QueuePacketWriteSemantics.width p) (60%num)).
Definition lane_statements p : seq LoCircuit.LoCircuit.stmt := [::lane_declaration p; @Sfcnct VarOrder.T (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p) (QueuePacketWriteSemantics.QueuePacketWriteSemantics.driver p)].
Definition lane_locations p := [::declaration_location p;drive_location p].
Definition source_at (pos:nat*nat) := nth (@Sskip VarOrder.T) (segment_source_table pos.1) pos.2.
Definition source_position_valid (pos:nat*nat) := (pos.2 < size (segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree.
Lemma all_actual_ast : map lane_statements DUTQueueFunctionWriteBindings.DUTQueueFunctionWriteBindings.lanes = map (fun p => map source_at (lane_locations p)) DUTQueueFunctionWriteBindings.DUTQueueFunctionWriteBindings.lanes.
Proof. vm_compute. reflexivity. Qed.
Lemma lane_source_positions_valid : all (fun p=>all source_position_valid (lane_locations p)) DUTQueueFunctionWriteBindings.DUTQueueFunctionWriteBindings.lanes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma lane_actual_ast p : List.In p DUTQueueFunctionWriteBindings.DUTQueueFunctionWriteBindings.lanes -> lane_statements p=map source_at (lane_locations p).
Proof.
 intro Member. have Map:=all_actual_ast.
 have Indexed : List.Forall (fun q=>lane_statements q=map source_at (lane_locations q)) DUTQueueFunctionWriteBindings.DUTQueueFunctionWriteBindings.lanes.
 { clear Map. cbn [DUTQueueFunctionWriteBindings.DUTQueueFunctionWriteBindings.lanes]. repeat (apply List.Forall_cons; [vm_compute; reflexivity|]). constructor. }
 exact ((proj1 (List.Forall_forall _ _) Indexed) p Member).
Qed.
Definition position_check position (st:LoCircuit.LoCircuit.stmt) := match st with
 | Sreg reg => all (fun p =>
     if rid reg == QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p then position == declaration_position p else true) DUTQueueFunctionWriteBindings.DUTQueueFunctionWriteBindings.lanes
 | Sfcnct sink _ | Sinvalid sink => all (fun p =>
     if sink == QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p then position == drive_position p else true) DUTQueueFunctionWriteBindings.DUTQueueFunctionWriteBindings.lanes
 | _ => true end.
Fixpoint position_scan offset (ss:seq LoCircuit.LoCircuit.stmt) : bool := match ss with
 | [::] => true
 | st::tail => position_check offset st && position_scan offset.+1 tail end.
Lemma all_lane_positions_certificate : position_scan 0 lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma all_lanes_initial_known_certificate :
 all (fun p => QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p \in nut_initial_known) DUTQueueFunctionWriteBindings.DUTQueueFunctionWriteBindings.lanes = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions all_lane_positions_certificate.
Print Assumptions all_lanes_initial_known_certificate.
End DUTQueueFunctionWritePositions.
