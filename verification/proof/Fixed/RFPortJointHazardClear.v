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
From NutFixed Require Import RFPortJointNoAGates RFPortJointClockPins RFPortJointEntryHistory.
From NutFixed Require Import RFPortJointBits RFPortJointClockEX.
From NutFixed Require Import CSRPortPCCapture CSRPortPCRegisters RFPortJointFlushLine RFPortJointHazardClean.
Module RFJointHazardClear.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 EventPortCommitRegisters.EventPortCommitRegisters ForwardNodes.ForwardNodes RFJointBits.
Import RFJointFlushLine.
Lemma p8912:chain S.table S.base regs 1 8912%num 76397%num [::23135].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Step.
Context {choices p0 p1 older i0 s0 i1 s1} (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Theorem blocked :
 is_zero (Store.acc 7680%num (lane_store w))=false ->
 is_zero (Store.acc 8856%num (lane_store v))=false ->
 is_zero (Store.acc 8920%num (lane_store w))=true ->
 Store.acc 76397%num (lane_store v)<>[::true].
Proof.
 move=> Live Hit Clear Raised.
 have Snap:=PCPortRegisters.PCPortRegisters.snap w.
 have W:=RFJointHazardClean.captured v w Live Hit.
 have F0:=CSRPortPCCapture.CSRPortPCCapture.step v w CSRPortPCRegisters.CSRPortPCRegisters.Flag.
 unfold CSRPortPCCapture.CSRPortPCCapture.captured in F0.
 cbn [CSRPortPCRegisters.CSRPortPCRegisters.enable] in F0.
 rewrite Hit in F0.
 change (Store.acc 8315%num (lane_store w)=C.fit (Fuint 1) (Store.acc 8912%num (lane_store v))) in F0.
 unfold lane_store in W,F0,Raised,Clear.
 rewrite (path_value (PCPortRegisters.PCPortRegisters.snap v) _ _ _ _ p8912) Raised in F0.
 have [_ E]:=node_legacy _ _ _ _ _ _ _ (S.nodes Snap _ _ (find_member _ m9611)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in E. cbn [LoFirrtl.type_of_fexpr] in E.
 rewrite (wire Snap _ _ t8315) (wire Snap _ _ t8321) F0 W in E.
 have [_ [P _]]:=RFJointBits.raw Snap 8920%num 1072%num 1 1 RFJointHazardClean.m8920.
 have [_ [Q _]]:=RFJointBits.raw Snap 8350%num 1072%num 1 1 m8350.
 have X:=both Snap.
 have A:=Logic.eq_trans (Logic.eq_sym (proj1 X)) (proj2 X).
 rewrite (path_value Snap _ _ _ _ RFJointNoAGates.p8351) Q -P (path_value Snap _ _ _ _ p81799) E in A.
 have U:is_zero (C.fit (Fuint 1) (Store.acc 8920%num (C.current_values (view_state w))))=false by rewrite A.
 have D:=EventPortCommit.EventPortCommit.unfit _ _ U.
 by rewrite D in Clear.
Qed.
End Step.
Print Assumptions blocked.
End RFJointHazardClear.
