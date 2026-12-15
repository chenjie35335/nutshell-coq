From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel NutCoreStatic OriginalX0Assertion LoRFRegisterFacts TLBRegisterProjection.
From NutProof Require DUTFrontendOpcodeBindings DUTTValCSRBindings MscratchHistoryFrames.
Module CSRReturnAddressBindings.


Definition positions:seq nat:=[::19120;19402;19481;19718;19719;19720;19721;19722;19723;19724;19725;19726;19727;19728;19729;19730;19731;19732;20204;20206;20208].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_19120;lo_module_0_stmt_19402;lo_module_0_stmt_19481;lo_module_0_stmt_19718;lo_module_0_stmt_19719;lo_module_0_stmt_19720;lo_module_0_stmt_19721;lo_module_0_stmt_19722;lo_module_0_stmt_19723;lo_module_0_stmt_19724;lo_module_0_stmt_19725;lo_module_0_stmt_19726;lo_module_0_stmt_19727;lo_module_0_stmt_19728;lo_module_0_stmt_19729;lo_module_0_stmt_19730;lo_module_0_stmt_19731;lo_module_0_stmt_19732;lo_module_0_stmt_20204;lo_module_0_stmt_20206;lo_module_0_stmt_20208].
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
End CSRReturnAddressBindings.
