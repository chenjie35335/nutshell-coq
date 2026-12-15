From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
From NutProof Require MscratchHistoryFrames NutCoreValidIfTypeTable.
From NutProof Require Import DUTAdd64Membership.
Module IMCExceptionReferenceModeBindings.
Strategy -100 [nut_pending nut_initial_known].
Definition mode_driver_body : fexpr VarOrder.T := @Emux VarOrder.T (@Eref VarOrder.T 8902%num)(@Eref VarOrder.T 9777%num)(@Eref VarOrder.T 9776%num).
Definition mode_decl_prefix := take 54213 lo_module_0_stmts.
Definition mode_decl_suffix := drop 54214 lo_module_0_stmts.
Lemma mode_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54213 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9625%num) 2 (8903%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma mode_decl_bound : 54213 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_decl_split : lo_module_0_stmts = mode_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9625%num) 2 (8903%num)))::mode_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mode_decl_bound) mode_decl_nth. reflexivity. Qed.
Definition mode_drive_prefix := take 54598 lo_module_0_stmts.
Definition mode_drive_suffix := drop 54599 lo_module_0_stmts.
Lemma mode_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54598 = @Sfcnct VarOrder.T (9625%num) mode_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_drive_bound : 54598 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_drive_split : lo_module_0_stmts = mode_drive_prefix ++ (@Sfcnct VarOrder.T (9625%num) mode_driver_body)::mode_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mode_drive_bound) mode_drive_nth. reflexivity. Qed.
Lemma mode_is_reg : (9625%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_initial_known : (9625%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9625%num)) mode_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9625%num)) mode_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_drive_after : all (register_outside (9625%num)) mode_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 9625%num)nut_pending.
Proof. exact(MscratchHistoryFrames.MscratchHistoryFrames.initial_known_pending_frame _ mode_initial_known). Qed.
Definition nodes : seq (fstmt VarOrder.T) := [::lo_module_0_stmt_22796;lo_module_0_stmt_22885;lo_module_0_stmt_29961;lo_module_0_stmt_43978;lo_module_0_stmt_44022;lo_module_0_stmt_44023;lo_module_0_stmt_44024;lo_module_0_stmt_45323;lo_module_0_stmt_45330;lo_module_0_stmt_45337;lo_module_0_stmt_45348;lo_module_0_stmt_45547;lo_module_0_stmt_45548;lo_module_0_stmt_45549;lo_module_0_stmt_45556;lo_module_0_stmt_51428;lo_module_0_stmt_51433;lo_module_0_stmt_51548;lo_module_0_stmt_51553;lo_module_0_stmt_51566;lo_module_0_stmt_51603;lo_module_0_stmt_51686;lo_module_0_stmt_51782;lo_module_0_stmt_54318;lo_module_0_stmt_54319].
Definition statements : seq (fstmt VarOrder.T) := nodes++[::lo_module_0_stmt_54096;lo_module_0_stmt_54679].
Definition positions : seq nat := [::22796;22885;29961;43978;44022;44023;44024;45323;45330;45337;45348;45547;45548;45549;45556;51428;51433;51548;51553;51566;51603;51686;51782;54318;54319;54096;54679].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filters : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>In. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -slice in In. apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions);last exact In.
   move=>i Member. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Member).
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filters In).
Qed.
End IMCExceptionReferenceModeBindings.
