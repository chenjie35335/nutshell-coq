From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.

From NutProof Require ValueFlowCertificates ImmediatePayloadNodeSemantics.
From NutProof Require DecoderMaskProjection.
From NutFixed Require Import RFPortCSRFormat RFPortCSRImmediate.
From NutFixed Require CSRPortDecoderPaths CSRPortQueueRead CSRPortQueuePush CSRPortOpcode CSRPortOwnerFlow.
From NutFixed Require Import RFPortCSRInputs RFPortCSRRight.
From NutFixed Require Import RFPortJointSelect RFPortJointBits RFPortJointFormat.
Module RFJointPacket.
Import CSRRead RFCSRFormat RFJointSelect CSRPortQueueRead.CSRPortQueueRead
 CSRPortQueuePush.CSRPortQueuePush CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths RFCSRInputs.
Module Y:=RFJointFormat.
Definition small f:=match f with Y.Upper=>false|_=>true end.
Definition branch p:=RFCSRFormat.pick p 85479%num 84094%num.
Definition path p f s:=
 enabled s (branch p)=small f /\
 selects s (if small f then compressed p else normal p) (Some (Y.field p f)).
Lemma aliasC p:hit (RFCSRFormat.pick p 85478%num 84093%num) (ref (root (compressed p))).
Proof. case:p;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary result.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma shaped a: check a -> shape te (root a).
Proof.
 induction a as [x c f|x l L r R].
 - move/andP=> [B W]. have Ty:valid64 te (body f).
   { case:f B W=>[y|w b];first by move=> _ K; exact (wire snap _ K).
     move=> _ K. change (is_true (w==64)) in K. by rewrite (eqP K). }
   exact (proj1 (CSRRead.mux snap _ _ f None B Ty Logic.I)).
 - move/andP=> [/andP [B X] Y1]. exact (proj1 (binary64 snap Bor _ _ _ (or_intror Logic.eq_refl) B (L X) (R Y1))).
Qed.
Lemma linked a x:check a -> hit x (ref (root a)) ->
 shape te x /\ Store.acc x s=low 64 (Store.acc (root a) s).
Proof.
 move=> Ok Hit. have [A B]:=CSRRead.read snap _ _ Hit Logic.eq_refl.
 have Ty:=shaped a Ok. change (E.type_of_fexpr (ref (root a)) te=Fuint 64) in Ty.
 split;first exact (Logic.eq_trans A Ty). by rewrite B Ty T.value_ref T.fit_uint_low.
Qed.
Lemma raw p f:path p f s ->
 Store.acc (RFCSRFormat.pick p 85368%num 83982%num) s=Y.value f (Store.acc (word p) s).
Proof.
 move=> [Cond Shift].
 have [A V]:=linked _ _ (compressed_ok p) (aliasC p).
 have [B W]:=linked (normal p) _ (normal_ok p) (RFCSRImmediate.n85459 p).
 have [_ Out]:=CSRRead.mux snap _ _ (Wire (RFCSRFormat.pick p 85478%num 84093%num)) (Some (RFCSRFormat.pick p 85477%num 84092%num)) (RFCSRImmediate.n85350 p) A B.
 have [_ [Data Len]]:=Y.dut snap p f.
 change (enabled s (RFCSRFormat.pick p 85479%num 84094%num)=small f) in Cond.
 rewrite Out Cond. cbn [field_val arm_val].
 rewrite V W. case H:(small f) in Shift |- *.
 - have [_ Sel]:=RFJointSelect.actual snap _ _ Shift (compressed_ok p).
   rewrite Sel /bus /arm_val Data !low_low //.
   by rewrite -T.fit_uint_low (T.fit_at_width _ _ Len).
 - have [_ Sel]:=RFJointSelect.actual snap _ _ Shift (normal_ok p).
   rewrite Sel /bus /arm_val Data !low_low //.
   by rewrite -T.fit_uint_low (T.fit_at_width _ _ Len).
Qed.
Theorem packet p f : path p f s ->
 decoded Immediate p s=Y.value f (instruction (decoded Instruction p s)).
Proof.
 move=> H. have D:=path_value snap _ _ _ _ (rimm p). rewrite (raw p f H) in D.
 rewrite (word_value snap p). unfold decoded, fitted. unfold entry in D.
 rewrite D /instruction !T.fit_uint_low CSRPortOwnerFlow.CSRPortOwnerFlow.bottom.
 change (low 64 (low 64 (Y.value f (Store.acc (word p) s)))=
    Y.value f (low 32 (low 32 (low 64 (Store.acc (word p) s))))).
 rewrite !Y.normalized (low_low _ (leqnn 64)).
 have Cut:=Y.normalized f (low 64 (Store.acc (word p) s)).
 rewrite (low_low _ (Logic.eq_refl true:32<=64)) Y.normalized in Cut.
 by rewrite -Cut -T.fit_uint_low (T.fit_at_width _ _ (Y.width _ _)).
Qed.
End Runtime.
Print Assumptions packet.
End RFJointPacket.
