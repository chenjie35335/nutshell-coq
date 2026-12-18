From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import RFPortJointSignature RFPortJointSignatureMask RFPortJointField.
From NutFixed Require Import CheckerRows.
From NutFixed Require Import RFPortJointWBMatch RFPortJointWBTable RFPortJointWBExtras RFPortJointSignatureExtras RFPortJointWBPriority CSRPortDecoderTable.
From NutFixed Require Import CSRPortPriority RFPortJointWBSkip CSRPortDecoderFault CSRPortDecoderOverride CSRPortDecoderPaths.
Module RFJointWBKind.
Import RFJointSignature RFJointSignatureMask RFJointWBMatch.
Module D:=CSRPortDecoderTable.CSRPortDecoderTable.
Definition large (g:VarOrder.T):=g==55526%num.
Definition hi g:=if large g then 31 else RFJointWBSkip.hi g.
Definition lo g:=if large g then 0 else RFJointWBSkip.lo g.
Definition bad g:=if large g then zeros 32 else RFJointWBSkip.bad g.
Definition answer k:=RFJointWBPriority.evaluate (query k) (hi (gate k)) (lo (gate k)) (bad (gate k))
 (target k) (D.bottom true D.Kind) (D.program true D.Kind).
Definition writes k:=if answer k is Some t then extract 2 2 (C.fit (Fuint 4) t)==[::true] else false.
Lemma certified:all writes columns.
Proof. vm_compute;reflexivity. Qed.
Lemma bound g:hi g+1<=32.
Proof. rewrite /hi /RFJointWBSkip.hi. by case:(large _);case:(RFJointWBSkip.second _). Qed.
Local Opaque columns.
Section Live.
Context {choices phase states st te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma raw k v:
 List.In k columns -> pattern k (low 32 (Store.acc 83858%num s)) ->
 extract (hi (gate k)) (lo (gate k)) (low 32 (Store.acc 83858%num s))<>bad (gate k) ->
 answer k=Some v -> Store.acc 86126%num s=v.
Proof.
 move=> K /eqP H Ex Eval.
 have Size:=eqP (N.all_list_member _ _ _ _ sizes K).
 have Len:size (query k)=64 by rewrite /query size_zext Size.
 have Bound:hi (gate k)<64.
 { have B:=bound (gate k). rewrite addn1 in B. exact (leq_trans B (Logic.eq_refl true:32<=64)). }
 have Away:extract (hi (gate k)) (lo (gate k)) (Store.acc 83858%num s)<>bad (gate k).
 { unfold extract in Ex |- *. by rewrite (low_low _ (bound _)) in Ex. }
 have Head:CSRPortPriority.CSRPortPriority.root (D.bottom true D.Kind) (D.program true D.Kind)=86126%num
  by reflexivity.
 rewrite -Head.
 refine (RFJointWBPriority.priority _ _ _ _ Len choices phase _ te 83858%num (D.bottom true D.Kind)
    (CheckerRows.CheckerRows.wire snap _ _ (D.wires true))
    Bound Away (D.program true D.Kind) _ _ _ (lift _ _ _ Size H) Eval).
 move=> d e M. exact (CheckerSnapshot.CheckerSnapshot.nodes snap _ _ (D.member true D.Kind _ M)).
Qed.
Theorem intent k :
 List.In k columns -> pattern k (low 32 (Store.acc 83858%num s)) ->
 extract (hi (gate k)) (lo (gate k)) (low 32 (Store.acc 83858%num s))<>bad (gate k) ->
 CSRPortDecoderFault.CSRPortDecoderFault.clear true s ->
 extract 2 2 (Store.acc 85433%num s)=[::true].
Proof.
 move=> K Pat Avoid OK.
 have [Free _]:=CSRPortDecoderFault.CSRPortDecoderFault.normal snap true OK.
 have TK : TE.vtyp 86126%num te = Fuint 4 by apply (CSRPortDecoderPaths.CSRPortDecoderPaths.widths snap);reflexivity.
 have A:=N.all_list_member _ _ _ _ certified K.
 unfold writes in A. case E:(answer k)=>[v|] in A;last discriminate.
 have Kind:=raw k v K Pat Avoid E.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (CheckerSnapshot.CheckerSnapshot.nodes snap _ _ (CSRPortDecoderOverride.CSRPortDecoderOverride.member true lo_module_0_stmt_10955 ltac:(by left))) Logic.eq_refl.

 rewrite value_mux !value_ref value_literal in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite TK Kind in V.
 change (is_zero (Store.acc 86127%num s)=true) in Free.
 rewrite Free in V. change (Store.acc 85433%num s=C.fit (Fuint 4) (zext 0 v)) in V. rewrite V zext0. exact (eqP A).
Qed.
End Live.
Print Assumptions intent.
End RFJointWBKind.
