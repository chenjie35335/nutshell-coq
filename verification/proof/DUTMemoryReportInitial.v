From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoInitialRegisterSnapshot MemoryQueueInitial DUTMemoryReportFlagsBindings.
Module DUTMemoryReportInitial.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env.
Theorem initial_flags choices inputs states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true=Some states ->
 exists state, C.state_at [::] states=Some state /\
 forall lane, Store.acc (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.reg lane) (C.next_registers state)=[::false].
Proof.
 move=> Run.
 have [state [ports [statements [store [Root [Lookup Initialize]]]]]] :=
 LoInitialRegisterSnapshot.LoInitialRegisterSnapshot.successful_initial_registers choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states Run.
 have LookupTop : C.find_module (0%num) [::lo_module_0]=Some lo_module_0 by reflexivity.
 rewrite LookupTop in Lookup. have Equal:=Some_inj Lookup.
 have StmtsEqual:=f_equal (fun m:C.modul=>match m with FInmod _ _ ss | FExmod _ _ ss=>ss end) Equal.
 cbn in StmtsEqual. subst statements.
 exists state. split; first exact Root. move=> lane.
 rewrite (DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_split lane) in Initialize.
 have After := DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_after lane.
 destruct lane; (eapply MemoryQueueInitial.MemoryQueueInitial.initialize_zero; [exact After|exact Initialize]).
Qed.
Print Assumptions initial_flags.
End DUTMemoryReportInitial.
