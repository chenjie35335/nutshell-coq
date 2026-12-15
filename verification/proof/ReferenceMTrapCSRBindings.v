From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel NutCoreStatic OriginalX0Assertion LoRFRegisterFacts TLBRegisterProjection.
From NutProof Require DUTFrontendOpcodeBindings DUTMTrapCSRBindings MscratchHistoryFrames.
Module ReferenceMTrapCSRBindings.

Module K:=DUTMTrapCSRBindings.DUTMTrapCSRBindings.
Definition reg(k:K.kind):VarOrder.T:=match k with K.MEPC=>9669%num|K.MCause=>9667%num end.
Definition root(k:K.kind):VarOrder.T:=match k with K.MEPC=>20889%num|K.MCause=>14881%num end.
Definition old(k:K.kind):VarOrder.T:=match k with K.MEPC=>15952%num|K.MCause=>14882%num end.
Definition seed(k:K.kind):VarOrder.T:=match k with K.MEPC=>9821%num|K.MCause=>9819%num end.
Definition alias(k:K.kind):VarOrder.T:=match k with K.MEPC=>9820%num|K.MCause=>9818%num end.
Definition output(k:K.kind):VarOrder.T:=match k with K.MEPC=>8987%num|K.MCause=>8984%num end.
Definition positions:seq nat:=[::44162;44271;45513;45518;45523;45527;45532;45537;45543;45544;45545;46506;47425;48344;49271;50190;51109;51562;51563;51564;54074;54075;54274;54275;54276;54277;54501;54502;54657;54658].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_44162;lo_module_0_stmt_44271;lo_module_0_stmt_45513;lo_module_0_stmt_45518;lo_module_0_stmt_45523;lo_module_0_stmt_45527;lo_module_0_stmt_45532;lo_module_0_stmt_45537;lo_module_0_stmt_45543;lo_module_0_stmt_45544;lo_module_0_stmt_45545;lo_module_0_stmt_46506;lo_module_0_stmt_47425;lo_module_0_stmt_48344;lo_module_0_stmt_49271;lo_module_0_stmt_50190;lo_module_0_stmt_51109;lo_module_0_stmt_51562;lo_module_0_stmt_51563;lo_module_0_stmt_51564;lo_module_0_stmt_54074;lo_module_0_stmt_54075;lo_module_0_stmt_54274;lo_module_0_stmt_54275;lo_module_0_stmt_54276;lo_module_0_stmt_54277;lo_module_0_stmt_54501;lo_module_0_stmt_54502;lo_module_0_stmt_54657;lo_module_0_stmt_54658].
Lemma selected_slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma selected_bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma selected_filter:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Definition decl_index(k:K.kind):nat:=match k with K.MEPC=>54191|K.MCause=>54192 end.
Definition drive_index(k:K.kind):nat:=match k with K.MEPC=>54576|K.MCause=>54577 end.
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
Lemma delegation_wire_initial:TE.vtyp 9678%num(firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)=Fuint 64.
Proof. vm_compute;reflexivity. Qed.
Lemma delegation_wire_frame:all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside 9678%num)lo_module_0_stmts=true.
Proof. vm_compute;reflexivity. Qed.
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
End ReferenceMTrapCSRBindings.
