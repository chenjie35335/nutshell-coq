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
From NutFixed Require Import RFPortJointSignature RFPortJointSignatureUnique RFPortJointRightNonwriter RFPortJointRightOffRows ForwardNodes.
Module RFJointRightSignatureFlags.
Import RFJointSignature.
Definition permits x:=(x \in map gate columns) || (x \in map gate RFJointRightNonwriter.others).
Definition agrees a b:=(sink a != sink b) || (gate a==gate b).
Lemma coherent:all (fun a=>all (agrees a) columns) columns.
Proof. vm_compute;reflexivity. Qed.
Local Opaque columns RFJointRightNonwriter.others lo_module_0_stmts TE.vtyp.
Theorem selected {choices phase states state te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te)
 a x: List.In a columns -> is_zero (Store.acc (gate a) (C.current_values state))=false ->
 permits x -> ForwardNodes.CSRRead.enabled (C.current_values state) x=(x==gate a).
Proof.
 move=> A X Valid. unfold ForwardNodes.CSRRead.enabled.
 case E:(x==gate a);first by rewrite (elimT eqP E) X.
 move/orP:Valid=>[W|O].
 - have [b [Eq B]]:=proj1 (List.in_map_iff gate columns x) (N.mem_to_list_in _ _ W).
   subst x. case Y:(is_zero (Store.acc (gate b) (C.current_values state)));first reflexivity.
   have Same:=RFJointSignatureUnique.unique snap b a B A Y X.
   have D:=N.all_list_member _ _ _ _ (N.all_list_member _ _ _ _ coherent B) A.
   by rewrite /agrees Same eqxx E in D.
 - have [b [Eq B]]:=proj1 (List.in_map_iff gate RFJointRightNonwriter.others x) (N.mem_to_list_in _ _ O).
   subst x. by rewrite (RFJointRightOffRows.excluded snap a b A B X).
Qed.
Print Assumptions selected.
End RFJointRightSignatureFlags.
