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
Module RFJointTokenEquation.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Lemma p107:chain S.table S.base regs 1 107%num 2%num [::102825].
Proof. vm_compute;reflexivity. Qed.
Lemma p80175:chain S.table S.base regs 1 80175%num 2%num [::18551;23512;94048;102334].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp R.eval_module.
Section Run.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation y:=(C.next_registers (view_state v)).
Theorem step (token mark valid ready enable:bool):
 Store.acc 3566%num x=[::token] -> Store.acc 3542%num x=[::mark] ->
 Store.acc 80196%num x=[::valid] -> Store.acc 80162%num x=[::ready] -> Store.acc 80157%num x=[::enable] ->
 exists r out pf:bool,
 Store.acc 80154%num x=[::(out && ~~mark) || pf] /\
 Store.acc 3566%num y=[::is_zero (Store.acc 80175%num x) && is_zero (Store.acc 76%num x) &&
    RFJointTokenLaw.step token mark r out pf (valid && ready && enable)] /\
 Store.acc 3542%num y=[::is_zero (Store.acc 80175%num x) && RFJointTokenLaw.keep mark r out].
Proof.
 move=> T M Valid Ready En. have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have Push:=RFJointTokenInput.fresh Snap _ _ _ En Ready Valid.
 have [r [out [pf [Fire [Finish Mark]]]]]:=RFJointTokenRelease.outputs Snap _ M.
 have Drive:=RFJointTokenUpdate.drive Snap _ _ _ Fire T Push.
 have V:=RFJointTokenTypes.typed Snap 3565%num (Fuint 1) (or_intror (or_intror (or_introl Logic.eq_refl))).
 have Z:=RFJointTokenTypes.typed Snap 3541%num (Fuint 1) (or_intror (or_intror (or_intror (or_introl Logic.eq_refl)))).
 have Reset:Store.acc 107%num x=Store.acc 80175%num x.
 { unfold lane_store. by rewrite (path_value Snap _ _ _ _ p107) (path_value Snap _ _ _ _ p80175). }
 exists r,out,pf. split;first exact Finish.
 have E:=RFJointPageToken.next_value v V. have A:=RFJointPageAlready.next_value v Z.
 unfold lane_store in E,A,Reset |- *.
 rewrite E A Reset Drive Mark !RFJointPageFinish.single.
 by case: (is_zero (Store.acc 80175%num _));split.
Qed.
End Run.
Print Assumptions step.
End RFJointTokenEquation.
