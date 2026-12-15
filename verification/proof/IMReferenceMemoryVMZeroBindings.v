From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel NutCoreStatic OriginalX0Assertion LoRFRegisterFacts TLBRegisterProjection.
From NutProof Require DUTFrontendOpcodeBindings DUTTValCSRBindings MscratchHistoryFrames.
Module IMReferenceMemoryVMZeroBindings.


Definition positions:seq nat:=[::22791;25265;25266;25267;25268;25277;25484;25485;25486;25487;25496;25703;25704;25705;25706;25715;25907;25908;25909;25910;25919;26126;26127;26128;26129;26138;26345;26346;26347;26348;26357;26564;26565;26566;26567;26576;27642;27643;27644;27645;27654;27861;27862;27863;27864;27873;28080;28081;28082;28083;28092;28284;28285;28286;28287;28296].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_22791;lo_module_0_stmt_25265;lo_module_0_stmt_25266;lo_module_0_stmt_25267;lo_module_0_stmt_25268;lo_module_0_stmt_25277;lo_module_0_stmt_25484;lo_module_0_stmt_25485;lo_module_0_stmt_25486;lo_module_0_stmt_25487;lo_module_0_stmt_25496;lo_module_0_stmt_25703;lo_module_0_stmt_25704;lo_module_0_stmt_25705;lo_module_0_stmt_25706;lo_module_0_stmt_25715;lo_module_0_stmt_25907;lo_module_0_stmt_25908;lo_module_0_stmt_25909;lo_module_0_stmt_25910;lo_module_0_stmt_25919;lo_module_0_stmt_26126;lo_module_0_stmt_26127;lo_module_0_stmt_26128;lo_module_0_stmt_26129;lo_module_0_stmt_26138;lo_module_0_stmt_26345;lo_module_0_stmt_26346;lo_module_0_stmt_26347;lo_module_0_stmt_26348;lo_module_0_stmt_26357;lo_module_0_stmt_26564;lo_module_0_stmt_26565;lo_module_0_stmt_26566;lo_module_0_stmt_26567;lo_module_0_stmt_26576;lo_module_0_stmt_27642;lo_module_0_stmt_27643;lo_module_0_stmt_27644;lo_module_0_stmt_27645;lo_module_0_stmt_27654;lo_module_0_stmt_27861;lo_module_0_stmt_27862;lo_module_0_stmt_27863;lo_module_0_stmt_27864;lo_module_0_stmt_27873;lo_module_0_stmt_28080;lo_module_0_stmt_28081;lo_module_0_stmt_28082;lo_module_0_stmt_28083;lo_module_0_stmt_28092;lo_module_0_stmt_28284;lo_module_0_stmt_28285;lo_module_0_stmt_28286;lo_module_0_stmt_28287;lo_module_0_stmt_28296].
Lemma selected_slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma selected_bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma selected_filter:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma pending st:List.In st statements ->List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold firrtl.LoCircuit.LoCircuit.pending;apply List.filter_In;split.
 - rewrite -selected_slice in Member.
   apply(DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts positions).
   + move=>n In. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_bounds In).
   + exact Member.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_filter Member).
Qed.
End IMReferenceMemoryVMZeroBindings.
