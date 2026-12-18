From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutProof Require Import DecoderMaskProjection LoExpressionFacts.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot TLBExecution
 RFPortObservation RFPortJointWindow CSRPortIssueRegisters CSRPortIssueCapture
 DUTIssuePCContract PCPortRegisters PCPortReference CSRPortCursorBase.
Module EventReplayPacket.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation fit64:=(C.fit (Fuint 64)).
Local Notation narrow:=(C.fit (Fuint 39)).
Local Notation boot:=PCPortReference.PCPortReference.boot.
Local Notation retire:=PCPortReference.PCPortReference.retire.
Fixpoint inst x past:bits:=
 match past with
 |[::]=>Store.acc 8408%num x
 |t::older=>if is_zero (Store.acc 8924%num t) then inst t older else fit64 (Store.acc 8978%num t)
 end.
Fixpoint issue_pc x past:bits:=
 match past with
 |[::]=>narrow (Store.acc 7676%num x)
 |t::older=>if is_zero (Store.acc 8924%num t) then issue_pc t older else narrow (Store.acc 8977%num t)
 end.
Fixpoint reference x past:bits:=
 match past with
 |[::]=>Store.acc 11601%num x
 |t::older=>if is_zero (Store.acc 10444%num t) then retire (reference t older) t else boot
 end.
Section Runtime.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Lemma advance past: Store.acc 11601%num x=reference x past ->
 Store.acc 11601%num y=reference y (x::past).
Proof.
 move=> Prior.
 have Carry:=PCPortRegisters.PCPortRegisters.carry w PCPortRegisters.PCPortRegisters.Arch _ (view_root v).
 change (Store.acc 11601%num y=Store.acc 11601%num (C.next_registers (view_state v))) in Carry.
 rewrite Carry (PCPortReference.PCPortReference.next v) /PCPortReference.PCPortReference.step Prior.
 have Off:=CSRPortCursorBase.CSRPortCursorBase.no_sync (PCPortRegisters.PCPortRegisters.snap v).
 change (Store.acc 10430%num x=[::false]) in Off. by rewrite Off.
Qed.
End Runtime.
Theorem actual choices start past:forall xs prev phase i states (v:edge_view choices phase prev i states),
 RFObservation.logged choices start xs prev past ->
 Store.acc 8408%num (lane_store v)=inst (lane_store v) past /\
 narrow (Store.acc 7676%num (lane_store v))=issue_pc (lane_store v) past /\
 Store.acc 11601%num (lane_store v)=reference (lane_store v) past.
Proof.
 induction past as [|t older IH];move=> xs prev ph i states v Log.
 - exact (conj Logic.eq_refl (conj Logic.eq_refl Logic.eq_refl)).
 have [pre [before [j [w [Old [Eq _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log. subst t.
 have [I [P A]]:=IH _ _ _ _ _ w Old.
 have Word:=CSRPortIssueCapture.CSRPortIssueCapture.step w v CSRPortIssueRegisters.CSRPortIssueRegisters.Inst.
 change (Store.acc 8408%num (lane_store v)=if is_zero (Store.acc 8924%num (lane_store w))
    then Store.acc 8408%num (lane_store w) else fit64 (Store.acc 8978%num (lane_store w))) in Word.
 split;first by rewrite Word I.
 split;last exact (advance w v _ A).
 cbn [issue_pc]. case E:(is_zero (Store.acc 8924%num (lane_store w))).
 - by rewrite (DUTIssuePCContract.DUTIssuePCContract.issue_pc_hold_two_views _ _ _ _ _ _ _ _ w v E)
      fit_idempotent P.
 by rewrite (DUTIssuePCContract.DUTIssuePCContract.issue_pc_two_views _ _ _ _ _ _ _ _ w v E) fit_idempotent.
Qed.
Print Assumptions actual.
End EventReplayPacket.
