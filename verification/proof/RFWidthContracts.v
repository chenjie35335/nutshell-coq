From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel RFContracts RFBindings DUTAdd64Cone.
Module RFWidthContracts.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Import RFBindings.RFBindings.
Theorem rf1_actual_next_width choices phase previous inputs states :
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false = Some states ->
 exists state, C.state_at [::] states = Some state /\
 size (Store.acc rf1_id (C.next_registers state)) = 64.
Proof.
 move=> Run.
 have [state [types [word [Root [Value Next]]]]] := RFContracts.RFContracts.rf1_actual_edge_driver choices phase previous inputs states Run.
 exists state. split; first exact Root.
 by rewrite Next dut_fit_uint_low size_low.
Qed.
Print Assumptions rf1_actual_next_width.
End RFWidthContracts.
