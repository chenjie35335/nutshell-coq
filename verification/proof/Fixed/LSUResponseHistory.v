From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution
 LSUResponseRegister LSUResponsePredecessor.
Module LSUResponseHistory.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem narrow choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 80458%num (lane_store view) = [::true;true] ->
 exists prefix input before
 (prior:edge_view choices (F.Cycle (size prefix)) before input previous),
 xs = rcons prefix input /\ ProtocolRun.execute choices start prefix before /\
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::]
 before input false = Some previous /\
 Store.acc 80458%num (lane_store prior) = [::false;true] /\
 Store.acc 80161%num (lane_store prior) = [::true] /\
 Store.acc 80190%num (lane_store prior) = [::true] /\
 Store.acc 80519%num (lane_store prior) = [::true].
Proof.
 move=> Init Trace Live. case: xs /lastP Trace => [|prefix input] Trace.
 - change (Some start = Some previous) in Trace. injection Trace as Same. subst previous.
   have [old [Root [_ Zero]]] := LSUResponseRegister.LSUResponseRegister.initialized choices init start Init.
   rewrite (LSUResponseRegister.LSUResponseRegister.current_carry view old Root) Zero in Live.
   discriminate.
 - have [before [Earlier Eval]] := ProtocolRun.split_last choices start prefix input previous Trace.
   have [prior _] := successful_edge_view _ _ _ _ _ Eval.
   have Carry := LSUResponseRegister.LSUResponseRegister.current_carry view (view_state prior) (view_root prior).
   rewrite Carry in Live.
   have Facts := LSUResponsePredecessor.LSUResponsePredecessor.actual choices init start prefix
    (F.Cycle (size prefix)) before input previous prior Init Earlier Live.
   exists prefix,input,before,prior.
   exact (conj Logic.eq_refl (conj Earlier (conj Eval Facts))).
Qed.
Print Assumptions narrow.
End LSUResponseHistory.
