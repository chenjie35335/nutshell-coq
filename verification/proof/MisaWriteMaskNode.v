From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import MisaWriteMask ParameterizedRFTransitionCone.
Module MisaWriteMaskNode.
Module W := MisaWriteMask.MisaWriteMask.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Lemma mask_from_node choices phase path te store :
 N.final_node_equation choices phase path te store (43907%num) W.mask_body ->
 TE.vtyp (43907%num) te = Fuint 64 /\
 Store.acc (43907%num) store = nseq 64 true.
Proof.
 move=> Node.
 have [Typ Value] := P.node_legacy choices phase path te store (43907%num)
   W.mask_body Node Logic.eq_refl.
 rewrite W.mask_type in Typ, Value.
 rewrite W.mask_value in Value.
 split; [exact Typ | exact Value].
Qed.
Print Assumptions mask_from_node.
End MisaWriteMaskNode.
