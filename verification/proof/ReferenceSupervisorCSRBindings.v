From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel NutCoreStatic OriginalX0Assertion LoRFRegisterFacts TLBRegisterProjection.
From NutProof Require DUTFrontendOpcodeBindings DUTSupervisorCSRBindings MscratchHistoryFrames.
Module ReferenceSupervisorCSRBindings.


Definition reg(k:NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.kind):VarOrder.T:=match k with NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SEPC=>9655%num|NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SCause=>9659%num end.
Definition root(k:NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.kind):VarOrder.T:=match k with NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SEPC=>21084%num|NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SCause=>14887%num end.
Definition old(k:NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.kind):VarOrder.T:=match k with NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SEPC=>16097%num|NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SCause=>14888%num end.
Definition seed(k:NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.kind):VarOrder.T:=match k with NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SEPC=>9807%num|NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SCause=>9811%num end.
Definition alias(k:NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.kind):VarOrder.T:=match k with NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SEPC=>9806%num|NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SCause=>9810%num end.
Definition output(k:NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.kind):VarOrder.T:=match k with NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SEPC=>8963%num|NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SCause=>8969%num end.
Definition positions:seq nat:=[::44143;44144;44145;44147;44152;44263;45291;45296;45301;45305;45310;45315;45318;45319;45320;45321;46511;47430;48349;49276;50195;51114;51557;51558;51559;51560;54079;54081;54284;54285;54288;54289;54506;54508;54653;54662;54664].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_44143;lo_module_0_stmt_44144;lo_module_0_stmt_44145;lo_module_0_stmt_44147;lo_module_0_stmt_44152;lo_module_0_stmt_44263;lo_module_0_stmt_45291;lo_module_0_stmt_45296;lo_module_0_stmt_45301;lo_module_0_stmt_45305;lo_module_0_stmt_45310;lo_module_0_stmt_45315;lo_module_0_stmt_45318;lo_module_0_stmt_45319;lo_module_0_stmt_45320;lo_module_0_stmt_45321;lo_module_0_stmt_46511;lo_module_0_stmt_47430;lo_module_0_stmt_48349;lo_module_0_stmt_49276;lo_module_0_stmt_50195;lo_module_0_stmt_51114;lo_module_0_stmt_51557;lo_module_0_stmt_51558;lo_module_0_stmt_51559;lo_module_0_stmt_51560;lo_module_0_stmt_54079;lo_module_0_stmt_54081;lo_module_0_stmt_54284;lo_module_0_stmt_54285;lo_module_0_stmt_54288;lo_module_0_stmt_54289;lo_module_0_stmt_54506;lo_module_0_stmt_54508;lo_module_0_stmt_54653;lo_module_0_stmt_54662;lo_module_0_stmt_54664].
Lemma selected_slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma selected_bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma selected_filter:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Definition decl_index(k:NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.kind):nat:=match k with NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SEPC=>54198|NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SCause=>54196 end.
Definition drive_index(k:NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.kind):nat:=match k with NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SEPC=>54583|NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SCause=>54581 end.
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
End ReferenceSupervisorCSRBindings.
