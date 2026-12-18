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
 PCPortRegisters CSRPortCursorBase EventPortCommitRegisters.
From NutFixed Require Import EventPortCommit.
From NutFixed Require Import ForwardNodes CSRPortEntryRegister RFPortJointEntry.
From NutFixed Require Import RFPortJointEntryHistory RFPortJointWritePulse.
From NutFixed Require Import RFPortJointFlushLine RFPortJointBits RFPortJointNoAGates.
From NutFixed Require Import RFPortJointScoreCarry RFPortJointScoreBitUpdate RFPortJointScoreInterlock
 RFPortJointScoreMask RFPortJointScoreShift RFPortJointHazardPair RFPortJointHazardFire
 RFPortJointHazardData RFPortJointWBIssueRegisters RFPortJointWBIssueCapture.
Module RFJointScoreStep.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone RFPortJointWBIssueRegisters.RFPortJointWBIssueRegisters
 RFPortJointWBIssueCapture.RFPortJointWBIssueCapture.
Lemma rd:chain CheckerRows.CheckerRows.S.table CheckerRows.CheckerRows.S.base regs 5 8932%num 8496%num [::16880].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp CheckerRows.CheckerRows.S.base CheckerRows.CheckerRows.S.table C.reg_ids C.type_env C.pending regs.
Section Step.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Lemma target :
 Store.acc 8419%num y =
 if is_zero (Store.acc 8924%num x) then Store.acc 8419%num x else Store.acc 8496%num x.
Proof.
 have D:=step v w Destination.
 change (Store.acc 8362%num y=if is_zero (Store.acc 8924%num x)
   then Store.acc 8362%num x else C.fit (Fuint 5) (Store.acc 8932%num x)) in D.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have [W _]:=RFJointScoreMask.actual Snap true.
 change (size (Store.acc 8496%num x)=5) in W.
 unfold lane_store in *.
 rewrite (path_value (PCPortRegisters.PCPortRegisters.snap w) _ _ _ _ RFJointHazardPair.p8419) D.
 rewrite (path_value Snap _ _ _ _ rd) (path_value Snap _ _ _ _ RFJointHazardPair.p8419).
 case:(is_zero _);first reflexivity.
 by rewrite !fit_idempotent (fit_at_width _ _ W).
Qed.
Lemma entry_width:size (Store.acc 7680%num y) = 1.
Proof.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have Hold:=CSRPortEntryRegister.CSRPortEntryRegister.carry w CSRPortEntryRegister.CSRPortEntryRegister.Entry _ (view_root v).
 rewrite (CSRPortEntryRegister.CSRPortEntryRegister.next v _) /CSRPortEntryRegister.CSRPortEntryRegister.body /CSRPortEntryRegister.CSRPortEntryRegister.ref value_mux !value_ref value_literal in Hold.
 cbn [LoFirrtl.type_of_fexpr CSRPortEntryRegister.CSRPortEntryRegister.reg CSRPortEntryRegister.CSRPortEntryRegister.width lane_store] in Hold.
 rewrite (RFJointEntryHistory.width7679 Snap) in Hold.
 by rewrite /lane_store Hold fit_uint_low size_low.
Qed.
Definition invariant s:=size (Store.acc 81183%num s)=32 /\ size (Store.acc 7680%num s) = 1 /\ RFJointScoreInterlock.busy s.
Theorem transition :invariant x -> invariant y.
Proof.
 move=> [W [LenX IH]]. split;first exact (RFJointScoreCarry.width v w). split;first exact entry_width.
 move=> n Positive Id Enabled.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have Now:=PCPortRegisters.PCPortRegisters.snap w.
 have Present:=RFJointHazardFire.valid Now (negbTE Enabled).
 have Live:is_zero (Store.acc 7680%num y)=false.
 { rewrite (path_value Now _ _ _ _ RFJointNoAGates.p8409) in Present.
   apply (EventPortCommit.EventPortCommit.unfit (Fuint 1)). by rewrite /lane_store Present. }
 have Len:=RFJointHazardPair.bits Now true.
 have N:n<32 by rewrite -Id;exact (RFJointScoreShift.range _ Len).
 rewrite (RFJointScoreCarry.actual v w W Live).
 rewrite target in Id. case E:(is_zero (Store.acc 8924%num x)) in Id.
 - have [_ Earlier]:=RFJointEntryHistory.previous v w E Live.
   have EnOld:is_zero (Store.acc 8409%num x)=false.
   { unfold lane_store in *. by rewrite (path_value Snap _ _ _ _ RFJointNoAGates.p8409) (fit_at_width _ _ LenX). }
   have Entry:=EventPortCommit.EventPortCommit.bit_true _ (RFJointNoAGates.w8409 Snap) EnOld.
   have Same:=proj1 (locked v w) E Enable.
   change (Store.acc 8363%num y=Store.acc 8363%num x) in Same.
   have Old:~~is_zero (Store.acc 81261%num x)=true.
   { unfold lane_store in *. rewrite (RFJointHazardData.data Now Present) Same in Enabled.
     by rewrite (RFJointHazardData.data Snap Entry). }
   exact (RFJointScoreBitUpdate.retained Snap n Positive N Id Old (IH n Positive Id Old)).
 - exact (RFJointScoreBitUpdate.accepted Snap n Positive N E Id).
Qed.
End Step.
Print Assumptions transition.
End RFJointScoreStep.
