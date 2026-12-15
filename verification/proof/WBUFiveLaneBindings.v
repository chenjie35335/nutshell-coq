From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic OriginalX0Assertion
 LoRFRegisterFacts TLBRegisterProjection ALUWritebackPipelineContracts.
Module WBUFiveLaneBindings.






Strategy -100 [nut_pending nut_initial_known].
Inductive lane := AluLane | LsuLane | MduLane | CsrLane | MouLane.
Definition code (l:lane) : nat := match l with
 | AluLane => 0
 | LsuLane => 1
 | MduLane => 2
 | CsrLane => 3
 | MouLane => 4
 end.
Definition reg (l:lane) : VarOrder.T := match l with
 | AluLane => (7452%num)
 | LsuLane => (7450%num)
 | MduLane => (7448%num)
 | CsrLane => (7446%num)
 | MouLane => (7444%num)
 end.
Definition commit_port (l:lane) : VarOrder.T := match l with
 | AluLane => (8260%num)
 | LsuLane => (8259%num)
 | MduLane => (8258%num)
 | CsrLane => (8257%num)
 | MouLane => (8255%num)
 end.
Definition observed_port (l:lane) : VarOrder.T := match l with
 | AluLane => (7863%num)
 | LsuLane => (7862%num)
 | MduLane => (7861%num)
 | CsrLane => (7860%num)
 | MouLane => (7859%num)
 end.
Definition capture_node (l:lane) : VarOrder.T := match l with
 | AluLane => (7451%num)
 | LsuLane => (7449%num)
 | MduLane => (7447%num)
 | CsrLane => (7445%num)
 | MouLane => (7443%num)
 end.
Definition lane_of_nat (fu:nat) : lane :=
 match fu with 0=>AluLane | 1=>LsuLane | 2=>MduLane | 3=>CsrLane | _=>MouLane end.
Lemma lane_of_nat_code fu : fu < 5 -> code (lane_of_nat fu) = fu.
Proof. destruct fu as [|[|[|[|[|fu]]]]]; cbn; move=> Bound; try reflexivity; discriminate Bound. Qed.
Definition decl_position (l:lane) : nat := match l with
 | AluLane => 56170
 | LsuLane => 56171
 | MduLane => 56172
 | CsrLane => 56173
 | MouLane => 56174
 end.
Definition decl_prefix (l:lane) := take (decl_position l) lo_module_0_stmts.
Definition decl_suffix (l:lane) := drop (decl_position l).+1 lo_module_0_stmts.
Definition drive_position (l:lane) : nat := match l with
 | AluLane => 56837
 | LsuLane => 56838
 | MduLane => 56839
 | CsrLane => 56840
 | MouLane => 56841
 end.
Definition drive_prefix (l:lane) := take (drive_position l) lo_module_0_stmts.
Definition drive_suffix (l:lane) := drop (drive_position l).+1 lo_module_0_stmts.
Lemma decl_nth l : nth (@Sskip VarOrder.T) lo_module_0_stmts (decl_position l) =
 @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (reg l) 64 (1298%num)).
Proof. destruct l; first exact NutProof.ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.pipe_decl_nth. all: vm_compute; reflexivity. Qed.
Lemma drive_nth l : nth (@Sskip VarOrder.T) lo_module_0_stmts (drive_position l) =
 @Sfcnct VarOrder.T (reg l) (@Eref VarOrder.T (capture_node l)).
Proof. destruct l; first exact NutProof.ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.pipe_drive_nth. all: vm_compute; reflexivity. Qed.
Lemma decl_bound l : decl_position l < size lo_module_0_stmts.
Proof. destruct l; first exact NutProof.ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.pipe_decl_bound. all: vm_compute; reflexivity. Qed.
Lemma drive_bound l : drive_position l < size lo_module_0_stmts.
Proof. destruct l; first exact NutProof.ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.pipe_drive_bound. all: vm_compute; reflexivity. Qed.
Lemma decl_split l : lo_module_0_stmts = decl_prefix l ++
 @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (reg l) 64 (1298%num)) :: decl_suffix l.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ (decl_bound l)) (decl_nth l). reflexivity. Qed.
Lemma drive_split l : lo_module_0_stmts = drive_prefix l ++
 @Sfcnct VarOrder.T (reg l) (@Eref VarOrder.T (capture_node l)) :: drive_suffix l.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ (drive_bound l)) (drive_nth l). reflexivity. Qed.
Lemma reg_member l : reg l \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. destruct l; first exact NutProof.ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.pipe_is_register. all: vm_compute; reflexivity. Qed.
Lemma decl_before l : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (reg l)) (decl_prefix l) = true.
Proof. destruct l; first exact NutProof.ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.pipe_no_earlier_decl. all: vm_compute; reflexivity. Qed.
Lemma decl_after l : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (reg l)) (decl_suffix l) = true.
Proof. destruct l; first exact NutProof.ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.pipe_no_later_decl. all: vm_compute; reflexivity. Qed.
Lemma drive_after l : all (register_outside (reg l)) (drive_suffix l) = true.
Proof. destruct l; first exact NutProof.ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.pipe_no_later_drive. all: vm_compute; reflexivity. Qed.
Lemma initial_known l : reg l \in nut_initial_known.
Proof. destruct l; first exact NutProof.ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.pipe_initial_known. all: vm_compute; reflexivity. Qed.
Lemma pending_frame l : all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (reg l)) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (reg l) Member
   (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (initial_known l))).
Qed.
Definition positions := [::56232;56233;56234;56235;56236;56613;56614;56615;56616;56617;55734;55735;55736;55737;55738;55756;55866;56465].
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_56232;lo_module_0_stmt_56233;lo_module_0_stmt_56234;lo_module_0_stmt_56235;lo_module_0_stmt_56236;lo_module_0_stmt_56613;lo_module_0_stmt_56614;lo_module_0_stmt_56615;lo_module_0_stmt_56616;lo_module_0_stmt_56617;lo_module_0_stmt_55734;lo_module_0_stmt_55735;lo_module_0_stmt_55736;lo_module_0_stmt_55737;lo_module_0_stmt_55738;lo_module_0_stmt_55756;lo_module_0_stmt_55866;lo_module_0_stmt_56465].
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
 (@Emux VarOrder.T (@Eref VarOrder.T (8256%num))
 (@Eref VarOrder.T (commit_port l)) (@Eref VarOrder.T (reg l)))) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. apply pending. destruct l; cbn [capture_node commit_port reg statements List.In]; tauto. Qed.
Lemma observed_pending l : List.In (@Sfcnct VarOrder.T (observed_port l)
 (@Eref VarOrder.T (reg l))) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. apply pending. destruct l; cbn [observed_port reg statements List.In]; tauto. Qed.
Definition fields : seq (VarOrder.T * fgtyp) := [::(7452%num,Fuint 64);(7450%num,Fuint 64);(7448%num,Fuint 64);(7446%num,Fuint 64);(7444%num,Fuint 64);(8260%num,Fuint 64);(8259%num,Fuint 64);(8258%num,Fuint 64);(8257%num,Fuint 64);(8255%num,Fuint 64);(7863%num,Fuint 64);(7862%num,Fuint 64);(7861%num,Fuint 64);(7860%num,Fuint 64);(7859%num,Fuint 64);(8024%num,Fuint 64);(8025%num,Fuint 64);(7879%num,Fuint 3)].
Lemma initial_types : all (fun kv => TE.vtyp kv.1 (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == kv.2) fields = true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv => all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) fields = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reg_field l : List.In (reg l,Fuint 64) fields.
Proof. destruct l; cbn [reg fields List.In]; tauto. Qed.
Lemma commit_field l : List.In (commit_port l,Fuint 64) fields.
Proof. destruct l; cbn [commit_port fields List.In]; tauto. Qed.
Lemma observed_field l : List.In (observed_port l,Fuint 64) fields.
Proof. destruct l; cbn [observed_port fields List.In]; tauto. Qed.
Print Assumptions decl_split.
Print Assumptions drive_split.
Print Assumptions pending_frame.
Print Assumptions capture_pending.
Print Assumptions observed_pending.
End WBUFiveLaneBindings.
