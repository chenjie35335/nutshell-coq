From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel NutCoreStatic OriginalX0Assertion LoRFRegisterFacts TLBRegisterProjection.
From NutProof Require DUTFrontendOpcodeBindings MscratchHistoryFrames.
Module ReferenceMipCSRBindings.

Module K.
Inductive kind:=MIP.
End K.
Definition reg(k:K.kind):VarOrder.T:=match k with
|K.MIP=>9673%num end.
Definition root(k:K.kind):VarOrder.T:=match k with
|K.MIP=>14568%num end.
Definition old(k:K.kind):VarOrder.T:=match k with
|K.MIP=>14654%num end.
Definition seed(k:K.kind):VarOrder.T:=match k with
|K.MIP=>9825%num end.
Definition alias(k:K.kind):VarOrder.T:=match k with
|K.MIP=>9824%num end.
Definition output(k:K.kind):VarOrder.T:=match k with
|K.MIP=>8951%num end.
Definition positions:seq nat:=[::44253;46504;47423;48342;49269;50188;51107;51693;51762;54072;54270;54271;54499;54655].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_44253;lo_module_0_stmt_46504;lo_module_0_stmt_47423;lo_module_0_stmt_48342;lo_module_0_stmt_49269;lo_module_0_stmt_50188;lo_module_0_stmt_51107;lo_module_0_stmt_51693;lo_module_0_stmt_51762;lo_module_0_stmt_54072;lo_module_0_stmt_54270;lo_module_0_stmt_54271;lo_module_0_stmt_54499;lo_module_0_stmt_54655].
Lemma selected_slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma selected_bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma selected_filter:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Definition decl_index(k:K.kind):nat:=match k with
|K.MIP=>54189 end.
Definition drive_index(k:K.kind):nat:=match k with
|K.MIP=>54574 end.
Definition driver k:fexpr VarOrder.T:=@Emux VarOrder.T(@Eref VarOrder.T 8902%num)(@Eref VarOrder.T(seed k))(@Eref VarOrder.T(alias k)).
Definition decl_prefix k:=take(decl_index k)lo_module_0_stmts.
Definition decl_suffix k:=drop(decl_index k).+1 lo_module_0_stmts.
Definition drive_prefix k:=take(drive_index k)lo_module_0_stmts.
Definition drive_suffix k:=drop(drive_index k).+1 lo_module_0_stmts.
Lemma decl_nth k:nth(@Sskip VarOrder.T)lo_module_0_stmts(decl_index k)=@Sreg VarOrder.T(LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register(reg k)64 8903%num).
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma drive_nth k:nth(@Sskip VarOrder.T)lo_module_0_stmts(drive_index k)=@Sfcnct VarOrder.T(reg k)(driver k).
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma decl_bound k:decl_index k<size lo_module_0_stmts.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma drive_bound k:drive_index k<size lo_module_0_stmts.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma is_reg k:reg k \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma initial_known k:reg k \in nut_initial_known.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma decl_before k:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside(reg k))(decl_prefix k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma decl_after k:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside(reg k))(decl_suffix k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma drive_after k:all(register_outside(reg k))(drive_suffix k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma initial_output k:TE.vtyp(output k)(firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 64.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma frame_output k:all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside(output k))lo_module_0_stmts=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env nut_initial_known.
Lemma decl_split k:lo_module_0_stmts=decl_prefix k++(@Sreg VarOrder.T(LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register(reg k)64 8903%num))::decl_suffix k.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _(@Sskip VarOrder.T)_ _(decl_bound k))(decl_nth k). reflexivity. Qed.
Lemma drive_split k:lo_module_0_stmts=drive_prefix k++(@Sfcnct VarOrder.T(reg k)(driver k))::drive_suffix k.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _(@Sskip VarOrder.T)_ _(drive_bound k))(drive_nth k). reflexivity. Qed.
Lemma pending_frame k:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets(reg k))nut_pending.
Proof. exact(MscratchHistoryFrames.MscratchHistoryFrames.initial_known_pending_frame _(initial_known k)). Qed.
Lemma pending st:List.In st statements ->List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold firrtl.LoCircuit.LoCircuit.pending;apply List.filter_In;split.
 - rewrite -selected_slice in Member.
   apply(DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts positions).
   + move=>n In. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_bounds In).
   + exact Member.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_filter Member).
Qed.
End ReferenceMipCSRBindings.
