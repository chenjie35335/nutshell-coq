From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel NutCoreStatic OriginalX0Assertion LoRFRegisterFacts TLBRegisterProjection.
From NutProof Require DUTFrontendOpcodeBindings DUTTValCSRBindings MscratchHistoryFrames.
Module ReferenceTValCSRBindings.

Module K:=DUTTValCSRBindings.DUTTValCSRBindings.
Definition reg(k:K.kind):VarOrder.T:=match k with K.STVal=>9653%num|K.MTVal=>9665%num end.
Definition root(k:K.kind):VarOrder.T:=match k with K.STVal=>14562%num|K.MTVal=>14566%num end.
Definition old(k:K.kind):VarOrder.T:=match k with K.STVal=>14642%num|K.MTVal=>14716%num end.
Definition seed(k:K.kind):VarOrder.T:=match k with K.STVal=>9805%num|K.MTVal=>9817%num end.
Definition alias(k:K.kind):VarOrder.T:=match k with K.STVal=>9804%num|K.MTVal=>9816%num end.
Definition output(k:K.kind):VarOrder.T:=match k with K.STVal=>8960%num|K.MTVal=>8981%num end.
Definition positions:seq nat:=[::32070;32071;32108;32191;32229;32239;32243;32249;32259;32263;32269;32279;32283;32289;32299;32303;32309;32319;32323;32329;32339;32343;32349;44258;46507;46513;47426;47432;48345;48351;49272;49278;50191;50197;51110;51116;51604;51607;51656;51699;51764;51768;54076;54082;54278;54279;54290;54291;54503;54509;54659;54665].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_32070;lo_module_0_stmt_32071;lo_module_0_stmt_32108;lo_module_0_stmt_32191;lo_module_0_stmt_32229;lo_module_0_stmt_32239;lo_module_0_stmt_32243;lo_module_0_stmt_32249;lo_module_0_stmt_32259;lo_module_0_stmt_32263;lo_module_0_stmt_32269;lo_module_0_stmt_32279;lo_module_0_stmt_32283;lo_module_0_stmt_32289;lo_module_0_stmt_32299;lo_module_0_stmt_32303;lo_module_0_stmt_32309;lo_module_0_stmt_32319;lo_module_0_stmt_32323;lo_module_0_stmt_32329;lo_module_0_stmt_32339;lo_module_0_stmt_32343;lo_module_0_stmt_32349;lo_module_0_stmt_44258;lo_module_0_stmt_46507;lo_module_0_stmt_46513;lo_module_0_stmt_47426;lo_module_0_stmt_47432;lo_module_0_stmt_48345;lo_module_0_stmt_48351;lo_module_0_stmt_49272;lo_module_0_stmt_49278;lo_module_0_stmt_50191;lo_module_0_stmt_50197;lo_module_0_stmt_51110;lo_module_0_stmt_51116;lo_module_0_stmt_51604;lo_module_0_stmt_51607;lo_module_0_stmt_51656;lo_module_0_stmt_51699;lo_module_0_stmt_51764;lo_module_0_stmt_51768;lo_module_0_stmt_54076;lo_module_0_stmt_54082;lo_module_0_stmt_54278;lo_module_0_stmt_54279;lo_module_0_stmt_54290;lo_module_0_stmt_54291;lo_module_0_stmt_54503;lo_module_0_stmt_54509;lo_module_0_stmt_54659;lo_module_0_stmt_54665].
Lemma selected_slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma selected_bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma selected_filter:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Definition decl_index(k:K.kind):nat:=match k with K.STVal=>54199|K.MTVal=>54193 end.
Definition drive_index(k:K.kind):nat:=match k with K.STVal=>54584|K.MTVal=>54578 end.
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
End ReferenceTValCSRBindings.
