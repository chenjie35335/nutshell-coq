From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel NutCoreStatic OriginalX0Assertion LoRFRegisterFacts TLBRegisterProjection.
From NutProof Require DUTFrontendOpcodeBindings DUTTValCSRBindings MscratchHistoryFrames.
Module ReferenceMTValNormalBindings.


Definition positions:seq nat:=[::32071;32108;32191;32229;32239;32243;32249;32259;32263;32269;32279;32283;32289;32299;32303;32309;32319;32323;32329;32339;32343;32349;46507;47426;48345;49272;50191;51110].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_32071;lo_module_0_stmt_32108;lo_module_0_stmt_32191;lo_module_0_stmt_32229;lo_module_0_stmt_32239;lo_module_0_stmt_32243;lo_module_0_stmt_32249;lo_module_0_stmt_32259;lo_module_0_stmt_32263;lo_module_0_stmt_32269;lo_module_0_stmt_32279;lo_module_0_stmt_32283;lo_module_0_stmt_32289;lo_module_0_stmt_32299;lo_module_0_stmt_32303;lo_module_0_stmt_32309;lo_module_0_stmt_32319;lo_module_0_stmt_32323;lo_module_0_stmt_32329;lo_module_0_stmt_32339;lo_module_0_stmt_32343;lo_module_0_stmt_32349;lo_module_0_stmt_46507;lo_module_0_stmt_47426;lo_module_0_stmt_48345;lo_module_0_stmt_49272;lo_module_0_stmt_50191;lo_module_0_stmt_51110].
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
End ReferenceMTValNormalBindings.
