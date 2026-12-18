From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring LSURequestQuiet MemoryRequestZero.
Module LSURequestBus.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Import ActualFlatEdgeView ActualRegisterLane.
Lemma path : CheckerWiring.chain CheckerRows.CheckerRows.S.table
 CheckerRows.CheckerRows.S.base CheckerWiring.regs 1 105%num 80470%num [::93894;23192;18530;18216].
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem requests choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 is_zero (Store.acc 80458%num (lane_store view)) = false ->
 is_zero (Store.acc 1835%num (lane_store view)) = true /\
 is_zero (Store.acc 1852%num (lane_store view)) = true.
Proof.
 move=> Init Trace Nonzero.
 have Inner := LSURequestQuiet.LSURequestQuiet.inner choices init start xs
 phase previous sample states view Init Trace Nonzero.
 have Link := CheckerWiring.path_value (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view)
 1 105%num 80470%num [::93894;23192;18530;18216] path.
 have Fit := f_equal (C.fit (Fuint 1)) Inner.
 have Top := Logic.eq_trans Link Fit.
 have Quiet : is_zero (Store.acc 105%num (lane_store view)) = true by rewrite Top.
 exact (MemoryRequestZero.MemoryRequestZero.requests view Quiet).
Qed.
Print Assumptions requests.
End LSURequestBus.
