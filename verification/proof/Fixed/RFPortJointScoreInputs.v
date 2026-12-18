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
From NutProof Require ImmediatePayloadNodeSemantics.
From NutFixed Require Import RFPortJointBits RFPortJointScoreMask RFPortJointScoreSet.
Module RFJointScoreInputs.
Import CSRRead RFJointBits.
Definition gate_id (p:bool):=if p then 81254%num else 81257%num.
Definition gated (p:bool):=if p then 81244%num else 81247%num.
Definition source (p:bool):=if p then 81255%num else 81258%num.
Definition width (p:bool):=if p then 1 else 32.
Definition enable (p:bool):=if p then 8924%num else 81257%num.
Definition a p s:=Store.acc (RFJointScoreMask.address p) s.
Definition value p s:=if is_zero (Store.acc (enable p) s) then zeros 32 else RFJointScoreMask.mask (a p s).
Lemma select p:hit (gated p) (gate (ref (gate_id p)) (ref (RFJointScoreMask.dest p)) (num (width p) (zeros (width p)))).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma extract_mask p:hit (RFJointScoreMask.dest p) (ext 31 0 (source p)).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma size_value p s:size (value p s)=32.
Proof. rewrite /value /RFJointScoreMask.mask. case:(is_zero _);[apply size_zeros|apply size_low]. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Lemma fitted a:C.fit (Fuint 32) (zext 0 (RFJointScoreMask.mask a))=RFJointScoreMask.mask a.
Proof. rewrite zext0;apply T.fit_at_width;apply size_low. Qed.
Theorem field {choices phase states state te} (snap:S.snapshot choices phase states state te) p:
 good te (C.current_values state) (gated p) 32 (value p (C.current_values state)).
Proof.
 have [_ X]:=RFJointScoreMask.actual snap p.
 have [T0 _]:=raw snap _ _ _ _ (extract_mask p).
 have [D V]:=read snap _ _ (select p) Logic.eq_refl.
 rewrite /gate T.value_mux !T.value_ref T.value_literal in V.
 unfold gate in D.
 cbn [E.type_of_fexpr ref num] in D,V. rewrite T0 in D,V.
 have G:Store.acc (gate_id p) (C.current_values state)=Store.acc (enable p) (C.current_values state)
   by destruct p;[exact (RFJointScoreSet.selected snap)|reflexivity].
 split. { destruct p;exact D. } split;last exact (size_value p _).
 rewrite V G X /value /a.
 case:(is_zero _);first (destruct p;reflexivity).
 destruct p;apply fitted.
Qed.
Print Assumptions field.
End RFJointScoreInputs.
