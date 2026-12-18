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

From NutFixed Require Import RFPortCSRFormat.
From NutFixed Require Import RFPortCSRImmediate.
Module RFJointWBWidth.
Import CSRRead RFCSRFormat RFCSRImmediate.
Lemma normal_word {choices phase states st te} (snap:S.snapshot choices phase states st te) p :
 let s:=C.current_values st in
 extract 1 0 (Store.acc (pick p 83858%num 83813%num) s)=[::true;true] ->
 Store.acc (pick p 85479%num 84094%num) s=[::false].
Proof.
 move=> s Bits.
 have [T1 V1]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ (n86101 p))).
 have [_ V2]:=read snap _ _ (n85461 p) Logic.eq_refl.
 rewrite /bin LoExpressionFacts.value_binary T.value_ref in V2.
 cbn [ref E.type_of_fexpr num] in V2. rewrite T1 V1 Bits in V2.
 exact V2.
Qed.
Print Assumptions normal_word.
End RFJointWBWidth.
