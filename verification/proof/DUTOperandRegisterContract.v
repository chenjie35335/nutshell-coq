From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone ActualFlatEdgeView DUTOperandRegisterView ALUWritebackPipelineContracts.


Lemma operand_extract_fit word :
 DAC.fit (Fuint 64) (DAC.fit (Fuint 64) (extract 63 0 (DAC.fit (Fuint 64) word))) = DAC.fit (Fuint 64) word.
Proof.
 have Extract : extract 63 0 (DAC.fit (Fuint 64) word) = low 64 (DAC.fit (Fuint 64) word).
 { symmetry. exact (@low_as_extract 64 _ (Logic.eq_refl true)). }
 rewrite Extract -dut_fit_uint_low !NutProof.ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent. reflexivity.
Qed.
Theorem dut_left_operand_register choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (41619%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 DAC.fit (Fuint 64) (Store.acc (7574%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof. rewrite (dut_operand_41619_from_register choices phase previous inputs states view). exact (operand_extract_fit _). Qed.
Theorem dut_right_operand_register choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (41618%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 DAC.fit (Fuint 64) (Store.acc (7572%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof. rewrite (dut_operand_41618_from_register choices phase previous inputs states view). exact (operand_extract_fit _). Qed.
Print Assumptions dut_left_operand_register.
Print Assumptions dut_right_operand_register.
