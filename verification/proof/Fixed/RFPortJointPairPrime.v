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
From NutFixed Require Import RFPortJointBits.
From NutFixed Require Import RFPortJointDestBits RFPortJointPairKind FixedCSRCommon.
Module RFJointPairPrime.
Import CSRRead RFJointBits.
Definition chosen (r:bool) (o:VarOrder.T):VarOrder.T:=
 if o==52174%num then (if r then 52129%num else 52132%num) else
 if o==52368%num then (if r then 52323%num else 52326%num) else
 if o==54093%num then (if r then 54048%num else 54051%num) else
 if o==54279%num then (if r then 54234%num else 54237%num) else
 if o==54464%num then (if r then 54419%num else 54422%num) else
 if o==54647%num then (if r then 54604%num else 54607%num) else
 0%num.
Definition ok o:=
 hit (chosen false o) (bin Bcat (num 2 [::true;false]) (ref 52249%num)) &&
 hit (chosen true o) (bin Bcat (num 2 [::true;false]) (ref 52215%num)).
Lemma checked:all ok RFJointPairKind.outputs.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma prime x :
 hit x (bin Bcat (num 2 [::true;false]) (ref 52215%num)) ->
 forall b,good te s 52215%num 3 b -> good te s x 5 (b++[::true;false]).
Proof.
 move=> H b [Y [V L]].
 have [A B]:=P.cat_node _ _ _ _ _ x (num 2 [::true;false]) (ref 52215%num) 2 3 [::true;false] b
 Logic.eq_refl Logic.eq_refl Logic.eq_refl Y Logic.eq_refl V Logic.eq_refl L (S.nodes snap _ _ (find_member _ H)).
 split;first exact A. split;first exact B. by rewrite size_cat L.
Qed.
Theorem indexed out a b :
 out \in RFJointPairKind.outputs ->
 good te s 52249%num 3 a -> good te s 52215%num 3 b ->
 Store.acc (chosen false out) s=a++[::true;false] /\
 Store.acc (chosen true out) s=b++[::true;false].
Proof.
 move=> Out Left Right.
 have Facts:=elimT allP checked out Out. have /andP[A B]:=Facts.
 exact (conj (proj1 (proj2 (RFJointDestBits.prime snap _ A _ Left)))
    (proj1 (proj2 (prime _ B _ Right)))).
Qed.
End Run.
Print Assumptions indexed.
End RFJointPairPrime.
