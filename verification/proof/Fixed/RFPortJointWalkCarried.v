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
 PCPortRegisters RFPortJointTokenTypes RFPortJointPageToken RFPortJointPageAlready.
From NutFixed Require Import RFPortJointTokenLaw RFPortJointTokenRelease RFPortJointTokenInput
 RFPortJointTokenUpdate RFPortJointPageFinish.
From NutFixed Require Import RFPortJointWalkGate RFPortJointWalkFlagCone.
Module RFJointWalkCarried.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp R.eval_module.
Section Run.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Context {next sample' states'} (w:edge_view choices next states sample' states').
Local Notation y:=(lane_store w).
Theorem carried (token mark:bool):
 Store.acc 3566%num x=[::token] -> Store.acc 3542%num x=[::mark] ->
 Store.acc 3729%num x=[::false] -> Store.acc 3566%num y=[::true] ->
 Store.acc 3566%num x=[::true] /\ Store.acc 5222%num x=[::false].
Proof.
 move=> T M Push New. have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have [r [out [pf [G [_ [Fire _]]]]]]:=RFJointWalkGate.outputs Snap _ M.
 have Drive:=RFJointTokenUpdate.drive Snap _ _ _ Fire T Push.
 have V:=RFJointTokenTypes.typed Snap 3565%num (Fuint 1) (or_intror (or_intror (or_introl Logic.eq_refl))).
 rewrite (RFJointPageToken.current_carry w _ (view_root v)) (RFJointPageToken.next_value v V) in New.
 case:(is_zero _) in New;last discriminate.
 rewrite Drive RFJointPageFinish.single in New.
 have Good:token=true /\ (r && out)=false.
 { move: New. case:(is_zero _);destruct token,r,out,pf;cbn;intros;try discriminate;split;reflexivity. }
 have [B No]:=Good.
 rewrite B in T. by rewrite T G No.
Qed.
Theorem marked (a:bool):
 Store.acc 3542%num x=[::a] -> Store.acc 3542%num y=[::true] ->
 Store.acc 5222%num x=[::false] /\
 (Store.acc 3542%num x=[::true] \/ Store.acc 3700%num x=[::true]).
Proof.
 move=> M New. have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have [r [out [pf [G [O [_ [_ Mark]]]]]]]:=RFJointWalkGate.outputs Snap _ M.
 have Z:=RFJointTokenTypes.typed Snap 3541%num (Fuint 1) (or_intror (or_intror (or_intror (or_introl Logic.eq_refl)))).
 rewrite (RFJointPageAlready.current_carry w _ (view_root v)) (RFJointPageAlready.next_value v Z) in New.
 case:(is_zero _) in New;last discriminate.
 rewrite Mark RFJointPageFinish.single in New.
 rewrite G O M.
 by destruct r,out,a;try discriminate New;split;auto.
Qed.
End Run.
Print Assumptions carried.
Print Assumptions marked.
End RFJointWalkCarried.
