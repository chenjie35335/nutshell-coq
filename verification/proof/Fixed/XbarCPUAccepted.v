From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution XbarAcceptedSource XbarZeroValid XbarSourceNoFire NonzeroBand.
Module XbarCPUAccepted.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Import ActualFlatEdgeView ActualRegisterLane.
Lemma pulse_member : List.In
 (@Snode VarOrder.T 7257%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 7198%num) (@Eref VarOrder.T 7268%num))) lo_module_0_stmts.
Proof.
 apply XbarSourceNoFire.XbarSourceNoFire.member.
 unfold XbarSourceNoFire.XbarSourceNoFire.nodes; right; by left.
Qed.
Theorem valid choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 3515%num (lane_store view) = [::true] ->
 LoCircuit.LoCircuit.fit (Fuint 2) (Store.acc 7258%num (lane_store view)) = [::false;false] ->
 Store.acc 7222%num (lane_store view) = [::true].
Proof.
 move=> Init Trace Accepted Choice.
 have [_ Fire] := XbarAcceptedSource.XbarAcceptedSource.controls choices init start xs
 phase previous sample states view Init Trace Accepted.
 have Left := XbarAcceptedSource.XbarAcceptedSource.typed view 7198%num 1
 ltac:(unfold XbarAcceptedSource.XbarAcceptedSource.fields; right; right; right; by left).
 have Right := XbarAcceptedSource.XbarAcceptedSource.typed view 7268%num 1
 ltac:(unfold XbarAcceptedSource.XbarAcceptedSource.fields; right; by left).
 have [_ Live] := NonzeroBand.NonzeroBand.operands choices phase [::] (view_types view)
 (lane_store view) 7257%num 7198%num 7268%num 1 1 Left Right
 (view_nodes view _ _ (snode_is_pending _ _ _ pulse_member)) Fire.
 exact (XbarZeroValid.XbarZeroValid.selected view Choice Live).
Qed.
Print Assumptions valid.
End XbarCPUAccepted.
