From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import PCRegisterCapture RFPortWriteback.
Module RFCapture.
Import RFWriteback.
Strategy -100 [nut_pending nut_initial_known].
Definition commit_port (l:lane) : VarOrder.T := match l with
 | AluLane => (8860%num)
 | LsuLane => (8859%num)
 | MduLane => (8858%num)
 | CsrLane => (8857%num)
 | MouLane => (8855%num)
 end.
Definition capture_node (l:lane) : VarOrder.T := match l with
 | AluLane => (7451%num)
 | LsuLane => (7449%num)
 | MduLane => (7447%num)
 | CsrLane => (7445%num)
 | MouLane => (7443%num)
 end.
Definition decl_position (l:lane) : nat := match l with
 | AluLane => 93545
 | LsuLane => 93546
 | MduLane => 93547
 | CsrLane => 93548
 | MouLane => 93549
 end.
Definition decl_prefix (l:lane) := take (decl_position l) lo_module_0_stmts.
Definition decl_suffix (l:lane) := drop (decl_position l).+1 lo_module_0_stmts.
Definition drive_position (l:lane) : nat := match l with
 | AluLane => 94612
 | LsuLane => 94613
 | MduLane => 94614
 | CsrLane => 94615
 | MouLane => 94616
 end.
Definition drive_prefix (l:lane) := take (drive_position l) lo_module_0_stmts.
Definition drive_suffix (l:lane) := drop (drive_position l).+1 lo_module_0_stmts.
Lemma decl_nth l : nth (@Sskip VarOrder.T) lo_module_0_stmts (decl_position l) =
 @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (reg l) 64 (1298%num)).
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma drive_nth l : nth (@Sskip VarOrder.T) lo_module_0_stmts (drive_position l) =
 @Sfcnct VarOrder.T (reg l) (@Eref VarOrder.T (capture_node l)).
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma decl_bound l : decl_position l < size lo_module_0_stmts.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma drive_bound l : drive_position l < size lo_module_0_stmts.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma decl_split l : lo_module_0_stmts = decl_prefix l ++
 @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (reg l) 64 (1298%num)) :: decl_suffix l.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ (decl_bound l)) (decl_nth l). reflexivity. Qed.
Lemma drive_split l : lo_module_0_stmts = drive_prefix l ++
 @Sfcnct VarOrder.T (reg l) (@Eref VarOrder.T (capture_node l)) :: drive_suffix l.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ (drive_bound l)) (drive_nth l). reflexivity. Qed.
Lemma reg_member l : reg l \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma decl_before l : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (reg l)) (decl_prefix l) = true.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma decl_after l : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (reg l)) (decl_suffix l) = true.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma drive_after l : all (register_outside (reg l)) (drive_suffix l) = true.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma initial_known l : reg l \in nut_initial_known.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma pending_frame l : all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (reg l)) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (reg l) Member
   (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (initial_known l))).
Qed.
Definition positions := [::93607;93608;93609;93610;93611;94188;94189;94190;94191;94192;92702;92703;92704;92705;92706;92730;93040;94040].
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_93607;lo_module_0_stmt_93608;lo_module_0_stmt_93609;lo_module_0_stmt_93610;lo_module_0_stmt_93611;lo_module_0_stmt_94188;lo_module_0_stmt_94189;lo_module_0_stmt_94190;lo_module_0_stmt_94191;lo_module_0_stmt_94192;lo_module_0_stmt_92702;lo_module_0_stmt_92703;lo_module_0_stmt_92704;lo_module_0_stmt_92705;lo_module_0_stmt_92706;lo_module_0_stmt_92730;lo_module_0_stmt_93040;lo_module_0_stmt_94040].
Lemma actual_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun n => n < size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ready_filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false
 | Sfcnct v _ | Sinvalid v => ~~(v \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end) statements = true.
Proof. vm_compute. reflexivity. Qed.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -actual_slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Member).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (member _ Member).
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ready_filter Member).
Qed.
Lemma capture_pending l : List.In (@Snode VarOrder.T (capture_node l)
 (@Emux VarOrder.T (@Eref VarOrder.T (8856%num))
 (@Eref VarOrder.T (commit_port l)) (@Eref VarOrder.T (reg l)))) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. apply pending. destruct l; cbn [capture_node commit_port reg statements List.In]; tauto. Qed.
Lemma observed_pending l : List.In (@Sfcnct VarOrder.T (observed_port l)
 (@Eref VarOrder.T (reg l))) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. apply pending. destruct l; cbn [observed_port reg statements List.In]; tauto. Qed.
Definition fields : seq (VarOrder.T * fgtyp) := [::(7452%num,Fuint 64);(7450%num,Fuint 64);(7448%num,Fuint 64);(7446%num,Fuint 64);(7444%num,Fuint 64);(8860%num,Fuint 64);(8859%num,Fuint 64);(8858%num,Fuint 64);(8857%num,Fuint 64);(8855%num,Fuint 64);(8263%num,Fuint 64);(8262%num,Fuint 64);(8261%num,Fuint 64);(8260%num,Fuint 64);(8259%num,Fuint 64);(8424%num,Fuint 64);(8425%num,Fuint 64);(8279%num,Fuint 3)].
Local Transparent lo_module_0_stmts.
Lemma initial_types : all (fun kv => TE.vtyp kv.1 (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == kv.2) fields = true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv => all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) fields = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reg_field l : List.In (reg l,Fuint 64) fields.
Proof. destruct l; cbn [reg fields List.In]; tauto. Qed.
Lemma commit_field l : List.In (commit_port l,Fuint 64) fields.
Proof. destruct l; cbn [commit_port fields List.In]; tauto. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) id typ :
 List.In (id,typ) fields -> TE.vtyp id (ActualFlatEdgeView.view_types view) = typ.
Proof.
 move=> Member. apply ActualRegisterLane.lane_type_from_frame.
 - apply/eqP. exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member).
 - exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member).
Qed.
Theorem capture_lane {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) l :
 is_zero (Store.acc (8856%num) (ActualRegisterLane.lane_store view)) = false ->
 Store.acc (reg l) (firrtl.LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.view_state view)) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (commit_port l) (ActualRegisterLane.lane_store view)).
Proof.
 move=> Capture.
 exact (PCRegisterCapture.PCRegisterCapture.lane_enabled_capture view (reg l) 64 (1298%num) (capture_node l)
 (8856%num) (commit_port l) (decl_prefix l) (decl_suffix l) (drive_prefix l) (drive_suffix l)
 (decl_split l) (drive_split l) (reg_member l) (decl_before l) (decl_after l) (drive_after l)
 (capture_pending l) (field_type view _ _ (reg_field l)) (field_type view _ _ (commit_field l)) Capture).
Qed.
Theorem lane_two_views choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) l :
 is_zero (Store.acc (8856%num) (ActualRegisterLane.lane_store before)) = false ->
 Store.acc (reg l) (ActualRegisterLane.lane_store after) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (commit_port l) (ActualRegisterLane.lane_store before)).
Proof.
 move=> Capture.
 have Carry := ActualRegisterLane.lane_current_carry after (reg l) 64 (1298%num)
 (decl_prefix l) (decl_suffix l) (ActualFlatEdgeView.view_state before) (ActualFlatEdgeView.view_root before)
 (decl_split l) (decl_after l) (pending_frame l).
 rewrite Carry. exact (capture_lane before l Capture).
Qed.
End RFCapture.
Print Assumptions RFCapture.lane_two_views.
