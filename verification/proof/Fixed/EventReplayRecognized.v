From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutFixed Require Import RFPortJointWriterDefined RFPortJointReportBit.
Module EventReplayRecognized.
Import CheckerRows.CheckerRows ForwardNodes.CSRRead RFJointWriterDefined RFJointReportBit
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Definition recognized s:=has (fun p=>enabled s p.2) stages.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma any xs:checks xs ->pulse te s (top xs) (~~has (fun p=>enabled s p.2) xs).
Proof.
 elim:xs=>[|[v c] t IH];first by move=> _.
 cbn [checks]. move=> /andP[H T].
 have Next:=IH T.
 have V:=RFJointReportBit.mux snap _ _ _ _ false _ H ltac:(destruct t;reflexivity)
   (conj Logic.eq_refl Logic.eq_refl) Next.
 cbn [top has snd]. case:(enabled s c) in V |- *;exact V.
Qed.
Theorem actual:enabled s 50243%num=(enabled s 11610%num && ~~recognized s).
Proof.
 have [T [_ [D E]]]:=verified.
 have M:=RFJointReportBit.mux snap _ _ _ _ _ false D Logic.eq_refl (any _ T) (conj Logic.eq_refl Logic.eq_refl).
 have V:=proj2 (route snap _ _ _ E M).
 unfold enabled at 1. rewrite V /recognized. by case:(enabled s 11610%num);case:(has _ stages).
Qed.
End Current.
Print Assumptions actual.
End EventReplayRecognized.
