From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone OperandForwardMux.
Local Opaque DAC.fit.
Lemma operand_zero_gate_node choices phase path te store sink guard source enabled :
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Emux VarOrder.T (@Eref VarOrder.T guard) (@Econst VarOrder.T (Fuint 1) [::false])
 (@Eref VarOrder.T source)) ->
 TE.vtyp source te = Fuint 64 ->
 Store.acc guard store = [::enabled] ->
 TE.vtyp sink te = Fuint 64 /\
 Store.acc sink store = operand_mask64 (~~enabled) (Store.acc source store).
Proof.
 move=> Equation SourceType Guard.
 have [NodeType Value] := dut_add64_node_legacy_value _ _ _ _ _ _ _ Equation (Logic.eq_refl true).
 cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in NodeType, Value.
 rewrite SourceType in NodeType Value.
 split; first exact NodeType.
 unfold DAC.value in Value.
 cbn[DAC.L.eval_fexpr DAC.L.type_of_fexpr] in Value.
 rewrite SourceType in Value.
 cbn in Value.
 rewrite ?zext0 in Value.
 rewrite Guard in Value.
 destruct enabled; cbn[operand_mask64 is_zero] in Value |- *.
 - rewrite Value. reflexivity.
 - rewrite Value dut_fit_uint_low. reflexivity.
Qed.
Print Assumptions operand_zero_gate_node.
