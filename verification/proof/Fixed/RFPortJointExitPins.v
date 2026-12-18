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
From NutFixed Require Import RFPortJointExitRelease RFPortJointExitRegister RFPortJointExitBuffer RFPortJointExitMux.
Module RFJointExitPins.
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
Theorem pins (buf mark valid ready enable:bool):
 Store.acc 3554%num x=[::buf] -> Store.acc 3542%num x=[::mark] ->
 Store.acc 80196%num x=[::valid] -> Store.acc 80162%num x=[::ready] -> Store.acc 80157%num x=[::enable] ->
 exists z out pf:bool,
 Store.acc 92%num x=[::z] /\ Store.acc 3656%num x=[::if enable then buf else valid] /\
 (enable=false -> ready=z) /\
 Store.acc 3700%num x=[::out] /\
 Store.acc 80154%num x=[::(out && ~~mark) || pf] /\
 Store.acc 3554%num y=[::is_zero (Store.acc 80175%num x) && (if ~~enable || z then out else buf)] /\
 Store.acc 3542%num y=[::is_zero (Store.acc 80175%num x) && RFJointTokenLaw.keep mark (~~enable || z) out].
Proof.
 move=> B M Valid Ready En. have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have [z [Z [Cache [R [A [D Link]]]]]]:=RFJointExitMux.route Snap _ _ _ _ B En Ready Valid.
 have [r [out [pf [Port [V [_ [Finish Mark]]]]]]]:=RFJointExitRelease.outputs Snap _ M.
 rewrite Port in R. injection R as Rel. subst r.
 have Buf:=RFJointExitBuffer.drive Snap _ _ _ A D B V.
 have BufTy:=RFJointExitBuffer.typed Snap.
 have Ty:=RFJointTokenTypes.typed Snap 3541%num (Fuint 1) (or_intror (or_intror (or_intror (or_introl Logic.eq_refl)))).
 have Reset:Store.acc 107%num x=Store.acc 80175%num x.
 { unfold lane_store. by rewrite (path_value Snap _ _ _ _ p107) (path_value Snap _ _ _ _ p80175). }
 exists z,out,pf. split;first exact Z. split;first exact Cache. split;first exact Link.
 split;first exact V. split;first exact Finish.
 have E:=RFJointExitRegister.next_value v BufTy. have P:=RFJointPageAlready.next_value v Ty.
 unfold lane_store in E,P,Reset |- *.
 rewrite E P Reset Buf Mark !RFJointPageFinish.single.
 by case: (is_zero (Store.acc 80175%num _));split.
Qed.
End Run.
Print Assumptions pins.
End RFJointExitPins.
