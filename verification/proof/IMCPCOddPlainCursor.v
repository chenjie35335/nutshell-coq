From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCIBFActualCarryPCEven IBFActualOffsetEven IMCPCJointInvariantDraft IMCPCPlainCursorNoCapture LoadSynchronizedReceiptExecution.

Module IMCPCOddPlainCursor.
Lemma low_lsb n word:n<>0 ->lsb(low n word)=lsb word.
Proof. destruct n;first contradiction. move=>_. by destruct word. Qed.
Lemma lsb_cat_low3 word upper:lsb(cat(low 3 word)upper)=lsb word.
Proof. by destruct word. Qed.
Theorem actual_await_input choices initial whole current records q pending claim:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->IMCPCPlainCursorNoCapture.IMCPCPlainCursorNoCapture.plain_cursor claim ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices current q pending claim ->lsb(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim)=true ->
 exists anchor,claim=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput anchor /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices current q pending(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput anchor) /\
 lsb anchor=true /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim=low 39 anchor.
Proof.
 move=>Run Kind Realized Odd. destruct claim as[anchor|anchor offset|saved anchor jump|arch raw].
 - exists anchor. split;first reflexivity. split;first exact Realized. split;last reflexivity.
   exact(Logic.eq_trans(Logic.eq_sym(low_lsb 39 anchor ltac:(discriminate)))Odd).
 - destruct Realized as[State[Offset Chain]].
   have Parity:=IBFActualOffsetEven.IBFActualOffsetEven.actual_even choices initial whole current records Run.
   have LowParity:=f_equal lsb Offset.
   rewrite Parity(low_lsb 3 offset ltac:(discriminate))in LowParity.
   change(lsb(cat(low 3 offset)(extract 38 3 anchor))=true)in Odd.
   rewrite lsb_cat_low3 -LowParity in Odd. discriminate Odd.
 - destruct Realized as[State[Saved Chain]].
   have Parity:=IMCIBFActualCarryPCEven.IMCIBFActualCarryPCEven.actual_saved_even choices initial whole current records Run.
   have LowParity:=f_equal lsb Saved.
   rewrite !(low_lsb 39 _ ltac:(discriminate))Parity in LowParity.
   change(lsb(low 39 saved)=true)in Odd.
   rewrite(low_lsb 39 saved ltac:(discriminate))-LowParity in Odd. discriminate Odd.
 - contradiction.
Qed.
End IMCPCOddPlainCursor.
