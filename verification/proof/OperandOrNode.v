From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone.
Lemma operand_or_node choices phase path te store sink left right :
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T left) (@Eref VarOrder.T right)) ->
 TE.vtyp left te = Fuint 64 -> TE.vtyp right te = Fuint 64 ->
 TE.vtyp sink te = Fuint 64 /\
 Store.acc sink store = DAC.fit (Fuint 64) (orB (Store.acc left store) (Store.acc right store)).
Proof.
 move=> Equation LeftType RightType.
 have [NodeType Value] := dut_add64_node_legacy_value _ _ _ _ _ _ _ Equation (Logic.eq_refl true).
 cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in NodeType, Value.
 rewrite LeftType RightType in NodeType Value.
 split; first exact NodeType.
 unfold DAC.value in Value.
 cbn[DAC.L.eval_fexpr DAC.L.type_of_fexpr] in Value.
 rewrite LeftType RightType in Value.
 cbn in Value.
 rewrite ?zext0 in Value.
 exact Value.
Qed.
Print Assumptions operand_or_node.
