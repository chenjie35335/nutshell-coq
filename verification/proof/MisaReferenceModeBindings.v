From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
From NutProof Require MscratchHistoryFrames NutCoreValidIfTypeTable.
From NutProof Require Import DUTAdd64Membership.
Module MisaReferenceModeBindings.
Strategy -100 [nut_pending nut_initial_known].
Definition mode_driver_body : fexpr VarOrder.T := @Emux VarOrder.T (@Eref VarOrder.T 8902%num)(@Eref VarOrder.T 9783%num)(@Eref VarOrder.T 9782%num).
Definition mode_decl_prefix := take 54210 lo_module_0_stmts.
Definition mode_decl_suffix := drop 54211 lo_module_0_stmts.
Lemma mode_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54210 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9631%num) 8 (8903%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma mode_decl_bound : 54210 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_decl_split : lo_module_0_stmts = mode_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9631%num) 8 (8903%num)))::mode_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mode_decl_bound) mode_decl_nth. reflexivity. Qed.
Definition mode_drive_prefix := take 54595 lo_module_0_stmts.
Definition mode_drive_suffix := drop 54596 lo_module_0_stmts.
Lemma mode_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54595 = @Sfcnct VarOrder.T (9631%num) mode_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_drive_bound : 54595 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_drive_split : lo_module_0_stmts = mode_drive_prefix ++ (@Sfcnct VarOrder.T (9631%num) mode_driver_body)::mode_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mode_drive_bound) mode_drive_nth. reflexivity. Qed.
Lemma mode_is_reg : (9631%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_initial_known : (9631%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9631%num)) mode_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9631%num)) mode_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_drive_after : all (register_outside (9631%num)) mode_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 9631%num)nut_pending.
Proof. exact(MscratchHistoryFrames.MscratchHistoryFrames.initial_known_pending_frame _ mode_initial_known). Qed.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_44148;lo_module_0_stmt_51779;lo_module_0_stmt_54093;lo_module_0_stmt_54312;lo_module_0_stmt_54313;lo_module_0_stmt_54676].
Definition positions : seq nat := [::44148;51779;54093;54312;54313;54676].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (OX_N.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (OX_N.all_list_member _ _ _ _ filter_certificate Member).
Qed.
Definition checked_wires:=match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with
 |Some table=>all(fun id=>TE.find id table==Some(Fuint 8))[::9632%num;9782%num]|None=>false end.
Lemma canonical_wires:checked_wires=true.
Proof. vm_compute. reflexivity. Qed.
End MisaReferenceModeBindings.
