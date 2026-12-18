From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution LSUResponseRegister.
Module LSUResponseStarted.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem waiting choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 80458%num (lane_store view) = [::false;true] -> xs <> [::].
Proof.
 move=> Init Trace Wait Empty. subst xs.
 change (Some start = Some previous) in Trace. injection Trace as Same. subst previous.
 have [old [Root [_ Zero]]] := LSUResponseRegister.LSUResponseRegister.initialized choices init start Init.
 rewrite (LSUResponseRegister.LSUResponseRegister.current_carry view old Root) Zero in Wait.
 discriminate.
Qed.
Print Assumptions waiting.
End LSUResponseStarted.
