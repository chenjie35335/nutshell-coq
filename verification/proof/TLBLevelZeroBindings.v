From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion X0ConnectionEquations.
Module TLBLevelZeroBindings.
Definition level0_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (8604%num)) (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T (8857%num))).
Definition level0_decl_prefix := take 55250 lo_module_0_stmts.
Definition level0_decl_suffix := drop 55251 lo_module_0_stmts.
Lemma level0_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 55250 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (8858%num) 7 (8605%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma level0_decl_bound : 55250 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma level0_decl_split : lo_module_0_stmts = level0_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (8858%num) 7 (8605%num)))::level0_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ level0_decl_bound) level0_decl_nth. reflexivity. Qed.
Definition level0_drive_prefix := take 55710 lo_module_0_stmts.
Definition level0_drive_suffix := drop 55711 lo_module_0_stmts.
Lemma level0_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 55710 = @Sfcnct VarOrder.T (8858%num) level0_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma level0_drive_bound : 55710 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma level0_drive_split : lo_module_0_stmts = level0_drive_prefix ++ (@Sfcnct VarOrder.T (8858%num) level0_driver_body)::level0_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ level0_drive_bound) level0_drive_nth. reflexivity. Qed.
Lemma level0_is_reg : (8858%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma level0_initial_known : (8858%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma level0_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (8858%num)) level0_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma level0_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (8858%num)) level0_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma level0_drive_after : all (register_outside (8858%num)) level0_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma level0_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (8858%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 change (all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (8858%num)) nut_pending = true).
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (8858%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ level0_initial_known)).
Qed.
Definition positions : seq nat := [::55251;55295;55301;55302;55322;55691].
Definition statements : seq (fstmt VarOrder.T) := [::lo_module_0_stmt_55251;lo_module_0_stmt_55295;lo_module_0_stmt_55301;lo_module_0_stmt_55302;lo_module_0_stmt_55322;lo_module_0_stmt_55691].
Lemma actual_statements : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i => i < size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end) statements = true.
Proof. vm_compute. reflexivity. Qed.
Definition wires : seq VarOrder.T := [::(8426%num);(8857%num);(8858%num)].
Definition wire_width id := if id == (8426%num) then 2 else 7.
Lemma wire_types : all (fun id => TE.vtyp id (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == Fuint (wire_width id)) wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma wire_frames : all (fun id => all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside id) lo_module_0_stmts) wires = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- actual_statements. intro Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Member).
Qed.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 intro Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - exact (member st Member).
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ pending_filter Member).
Qed.
End TLBLevelZeroBindings.
