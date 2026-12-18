From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution LSUResponseRegister LSUReportPhaseGuards.
Module LSUReportPhaseInitial.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem state choices init start phase sample states(view:edge_view choices phase start sample states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 Store.acc 80458%num(lane_store view)=zeros 2.
Proof.
 move=> Init.
 have[old[Root[_ Zero]]]:=LSUResponseRegister.LSUResponseRegister.initialized choices init start Init.
 rewrite(LSUResponseRegister.LSUResponseRegister.current_carry view old Root). exact Zero.
Qed.
Theorem quiet choices init start phase sample states(view:edge_view choices phase start sample states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 LSUReportPhaseGuards.LSUReportPhaseGuards.partial(lane_store view)=false /\
 LSUReportPhaseGuards.LSUReportPhaseGuards.normal(lane_store view)=false.
Proof.
 move=> Init. have Zero:=state choices init start phase sample states view Init.
 split;first by rewrite /LSUReportPhaseGuards.LSUReportPhaseGuards.partial Zero.
 case E:(LSUReportPhaseGuards.LSUReportPhaseGuards.normal(lane_store view));last reflexivity.
 have Bad:=LSUReportPhaseGuards.LSUReportPhaseGuards.normal_state choices init start [::] phase start sample states view Init Logic.eq_refl E.
 case:Bad;rewrite Zero;discriminate.
Qed.
Print Assumptions quiet.
End LSUReportPhaseInitial.
