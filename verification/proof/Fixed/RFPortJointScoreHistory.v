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
From NutFixed Require Import RFPortJointScoreStep RFPortJointScoreRegister RFPortObservation.
Module RFJointScoreHistory.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFJointScoreStep.
Local Opaque lo_module_0_stmts TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs R.eval_module.
Theorem prefix choices init start xs prev past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs prev past ->
 forall phase i states (v:edge_view choices phase prev i states), invariant (lane_store v).
Proof.
 move=> Init Log. induction Log as [|p older old0 j prev st Tail IH Eval Root].
 - move=> phase i states v.
   have [st [At [_ Zero]]]:=CSRPortEntryCold.initial choices _ _ CSRPortEntryRegister.CSRPortEntryRegister.Entry Init.
   have E:Store.acc 7680%num (lane_store v)=[::false]:=
    Logic.eq_trans (CSRPortEntryRegister.CSRPortEntryRegister.carry v CSRPortEntryRegister.CSRPortEntryRegister.Entry _ At) Zero.
   have [r [Root [_ Cold]]]:=RFJointScoreRegister.initialized choices _ _ Init.
   split;first by rewrite (RFJointScoreRegister.current_carry v _ Root) Cold size_zeros.
   split;first by rewrite E.
   move=> n Positive Id En. have Snap:=PCPortRegisters.PCPortRegisters.snap v.
   have Bad:=RFJointHazardFire.valid Snap (negbTE En).
   unfold lane_store in E.
   by rewrite (path_value Snap _ _ _ _ RFJointNoAGates.p8409) E in Bad.
 - move=> phase i states v. have [w _]:=successful_edge_view _ _ _ _ _ Eval.
   exact (transition w v (IH _ _ _ w)).
Qed.
Print Assumptions prefix.
End RFJointScoreHistory.
