From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMPCPlainCursorNoCapture IBFActualOffsetEven IMCFCapturePCEven.
Module IMPCOddPlainCursor.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module Plain:=IMPCPlainCursorNoCapture.IMPCPlainCursorNoCapture.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module Even:=IMCFCapturePCEven.IMCFCapturePCEven.
Lemma lsb_cat_low3 word upper:lsb(cat(low 3 word)upper)=lsb word.
Proof. by destruct word. Qed.
Theorem actual_await_input choices initial whole current records q pending claim:
 S.execution choices initial whole current records ->Plain.plain_cursor claim ->
 J.cursor_realized choices current q pending claim ->lsb(J.next_cf_pc claim)=true ->
 exists anchor,claim=J.AwaitInput anchor /\J.cursor_realized choices current q pending(J.AwaitInput anchor) /\
 lsb anchor=true /\J.next_cf_pc claim=low 39 anchor.
Proof.
 move=>Run Kind Realized Odd. destruct claim as[anchor|anchor offset|saved anchor jump|arch raw].
 - exists anchor. split;first reflexivity. split;first exact Realized. split;last reflexivity.
   exact(Logic.eq_trans(Logic.eq_sym(Even.low_lsb 39 anchor ltac:(discriminate)))Odd).
 - destruct Realized as[State[Offset Chain]].
   have Parity:=IBFActualOffsetEven.IBFActualOffsetEven.actual_even choices initial whole current records Run.
   have LowParity:=f_equal lsb Offset.
   rewrite Parity(Even.low_lsb 3 offset ltac:(discriminate))in LowParity.
   change(lsb(cat(low 3 offset)(extract 38 3 anchor))=true)in Odd.
   rewrite lsb_cat_low3 -LowParity in Odd. discriminate Odd.
 - destruct Realized as[State[Saved Chain]].
   have Parity:=IBFActualCarryPCEven.IBFActualCarryPCEven.actual_saved_even choices initial whole current records Run.
   have LowParity:=f_equal lsb Saved.
   rewrite !(Even.low_lsb 39 _ ltac:(discriminate))Parity in LowParity.
   change(lsb(low 39 saved)=true)in Odd.
   rewrite(Even.low_lsb 39 saved ltac:(discriminate))-LowParity in Odd. discriminate Odd.
 - contradiction.
Qed.
Print Assumptions actual_await_input.
End IMPCOddPlainCursor.
