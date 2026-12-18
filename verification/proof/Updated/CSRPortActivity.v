From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import EventPortCommit CSRPortData CSRPortDecode CSRPortResetLift.
Module CSRPortActivity.
Import CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortResetLift.CSRPortResetLift.
Module Commit := EventPortCommit.EventPortCommit.
(* Software writes, pending-interrupt writes, synchronous traps, trap value
   sources and xRET.  None of these controls is assumed permanently off. *)
Definition idle x :=
 active x 76030%num = true \/
 (is_zero (Store.acc 79007%num x) = true /\ is_zero (Store.acc 78911%num x) = true /\
  active x 77883%num = false /\ active x 78821%num = false /\ active x 78801%num = false /\
  active x 78021%num = false /\ active x 78119%num = false /\ active x 78221%num = false).
Definition inactive q s :=
 active s 11610%num = false /\ match q with None => True | Some x => idle x end.
Definition active_requests (issue:option Store.t -> Store.t -> Prop) q s :=
 ~ inactive q s -> issue q s.
Definition protocol issue choices inputs :=
 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs ->
 requests (active_requests issue) choices inputs.
Lemma disabled x y : is_zero x = true ->
 is_zero (run_binop Band 1 1 x y) = true.
Proof.
 move=> Z. case E:(is_zero (run_binop Band 1 1 x y)); first reflexivity.
 unfold run_binop in E. have H := Commit.first_active (Fuint 1) (Fuint 1) x y (Commit.unfit _ _ E).
 by rewrite Z in H.
Qed.
Definition decidable (P:Prop) := P \/ ~ P.
Lemma dec_and P Q : decidable P -> decidable Q -> decidable (P /\ Q).
Proof. unfold decidable. tauto. Qed.
Lemma dec_or P Q : decidable P -> decidable Q -> decidable (P \/ Q).
Proof. unfold decidable. tauto. Qed.
Lemma dec_bit (x y:bool) : decidable (x=y).
Proof. unfold decidable. destruct (Bool.bool_dec x y); auto. Qed.
Lemma decide q s : inactive q s \/ ~ inactive q s.
Proof.
 unfold inactive. apply dec_and; first apply dec_bit.
 destruct q as [x|]; last by left.
 unfold idle. apply dec_or; first apply dec_bit.
 repeat (apply dec_and; first apply dec_bit). apply dec_bit.
Qed.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma restore_issue (issue:option Store.t -> Store.t -> Prop)
 (silence:forall q s, inactive q s -> issue q s) choices inputs result :
 generated_lo_run choices inputs = Some result ->
 protocol issue choices inputs ->
 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs -> requests issue choices inputs.
Proof.
 move=> Run Req Pos.
 refine (restore (active_requests issue) (monitored issue) _ choices inputs result Run Pos (Req Pos)).
 move=> older prev current _. unfold monitored.
 case:(LoCircuit.LoCircuit.state_at [::] current) => [st|] //.
 move=> H. case:(decide (CSRPortResetRun.CSRPortResetRun.values older) (LoCircuit.LoCircuit.current_values st)) => A.
 - exact (silence _ _ A).
 - exact (H A).
Qed.
Print Assumptions restore_issue.
End CSRPortActivity.
