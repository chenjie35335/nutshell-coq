From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters RFPortJointTokenIdle RFPortJointTokenRoute RFPortJointTokenQuietTypes
 RFPortJointPageLoadPF RFPortJointPageStorePF.
Module RFJointTokenPriorFault.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Theorem preserved {choices p0 p1 prev i0 s0 i1 s1}
 (v:edge_view choices p0 prev i0 s0) (w:edge_view choices p1 s0 i1 s1):
 Store.acc 4301%num (lane_store v)=[::false] ->
 Store.acc 4299%num (lane_store v)=[::false] ->
 Store.acc 80464%num (lane_store w)=[::false].
Proof.
 move=> LD ST. have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have X:=RFJointTokenQuietTypes.typed Snap 4301%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Y:=RFJointTokenQuietTypes.typed Snap 4299%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 apply (RFJointTokenRoute.quiet (PCPortRegisters.PCPortRegisters.snap w)).
 - rewrite (RFJointPageLoadPF.current_carry w _ (view_root v)) (RFJointPageLoadPF.next_value v X) LD.
   by case:(is_zero _).
 - rewrite (RFJointPageStorePF.current_carry w _ (view_root v)) (RFJointPageStorePF.next_value v Y) ST.
   by case:(is_zero _).
Qed.
Theorem idle {choices p0 p1 prev i0 s0 i1 s1}
 (v:edge_view choices p0 prev i0 s0) (w:edge_view choices p1 s0 i1 s1):
 Store.acc 3566%num (lane_store v)=[::false] -> is_zero (Store.acc 5059%num (lane_store v))=true ->
 Store.acc 80464%num (lane_store w)=[::false].
Proof.
 move=> Token Inactive.
 have [LD ST]:=RFJointTokenIdle.idle (PCPortRegisters.PCPortRegisters.snap v) Token Inactive.
 exact (preserved v w LD ST).
Qed.
Theorem initial choices init start phase sample states (v:edge_view choices phase start sample states):
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 Store.acc 80464%num (lane_store v)=[::false].
Proof.
 move=> Init. have [a [Root [_ Val]]]:=RFJointPageLoadPF.initialized choices init start Init.
 have [b [R0 [_ W]]]:=RFJointPageStorePF.initialized choices init start Init.
 apply (RFJointTokenRoute.quiet (PCPortRegisters.PCPortRegisters.snap v)).
 - by rewrite (RFJointPageLoadPF.current_carry v _ Root) Val.
 - by rewrite (RFJointPageStorePF.current_carry v _ R0) W.
Qed.
Print Assumptions idle.
Print Assumptions initial.
End RFJointTokenPriorFault.
