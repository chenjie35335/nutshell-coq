From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone OperandForwardMux.
Lemma fit_or64 left right : size left = 64 -> size right = 64 ->
 DAC.fit (Fuint 64) (orB left right) = orB left right.
Proof. move=> Left Right. apply dut_fit_at_width. rewrite size_orB Left Right. reflexivity. Qed.
Theorem operand_fitted_forward_mux ex wb exdata wbdata rfdata :
 DAC.fit (Fuint 64) (orB
 (DAC.fit (Fuint 64) (orB
 (DAC.fit (Fuint 64) (orB (zeros 64) (operand_mask64 ex exdata)))
 (operand_mask64 (wb && ~~ex) wbdata)))
 (operand_mask64 (~~ex && ~~wb) rfdata)) =
 low 64 (if ex then exdata else if wb then wbdata else rfdata).
Proof.
 rewrite !fit_or64; try solve [rewrite ?dut_fit_uint_low !size_low ?size_orB !operand_mask64_size ?size_zeros; reflexivity].
 exact (operand_forward_mux ex wb exdata wbdata rfdata).
 all: repeat first [rewrite dut_fit_uint_low | rewrite size_low | rewrite size_orB | rewrite operand_mask64_size | rewrite size_zeros].
 all: reflexivity.
Qed.
Print Assumptions operand_fitted_forward_mux.
