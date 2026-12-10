From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import DecoderPriorityProjection.
Module DecoderPriorityWideningSemantics.
Lemma mux_constant_reference_tag choices phase path te store sink cond tail
 tail_width literal_width width literal n tag rest :
 maxn literal_width tail_width=width -> Nat.max literal_width tail_width=width ->
 size literal=literal_width -> TE.vtyp tail te=Fuint tail_width -> size (Store.acc tail store)=tail_width ->
 low n literal=from_nat n tag -> low n (Store.acc tail store)=from_nat n rest ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Emux VarOrder.T (@Eref VarOrder.T cond) (@Econst VarOrder.T (Fuint literal_width) literal) (@Eref VarOrder.T tail)) ->
 TE.vtyp sink te=Fuint width /\ size (Store.acc sink store)=width /\
 low n (Store.acc sink store)=from_nat n (if is_zero (Store.acc cond store) then rest else tag).
Proof.
 intros MaxSS MaxNat LiteralSize TailType TailSize Literal Tail Equation.
 have [Typ [Width Value]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_constant_reference_low choices phase path te store sink cond tail tail_width literal_width width literal n MaxSS MaxNat LiteralSize TailType TailSize Equation.
 rewrite Literal Tail in Value. split; first exact Typ. split; first exact Width.
 destruct (is_zero (Store.acc cond store)); exact Value.
Qed.
Print Assumptions mux_constant_reference_tag.
End DecoderPriorityWideningSemantics.
