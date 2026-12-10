From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTRFForwardedOperands DUTZeroIndexForwarding.
Module DUTMemoryZeroWriteOperandActual.
Theorem actual_zero {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 8098%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5 ->
 Store.acc 8102%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 8325%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=> Index Kind.
 have[ex1[wb1[ex2[wb2[Flags[Left Right]]]]]]:=DUTRFForwardedOperands.DUTRFForwardedOperands.actual_register_source_operands _ _ _ _ _ view.
 have[E1[W1[E2 W2]]]:=Flags.
 have EX:=DUTZeroIndexForwarding.DUTZeroIndexForwarding.zero_disables_46006 view Index.
 have WB:=DUTZeroIndexForwarding.DUTZeroIndexForwarding.zero_disables_46130 view Index.
 rewrite E2 in EX. injection EX as ExFalse. subst ex2.
 rewrite W2 in WB. injection WB as WbFalse. subst wb2.
 rewrite(Right Kind). unfold DUTRFForwardedOperands.DUTRFForwardedOperands.forwarded,DUTRFForwardedOperands.DUTRFForwardedOperands.bank_value.
 cbn[DUTRFIndexedReadCore.DUTRFIndexedReadCore.read_index]. rewrite Index. reflexivity.
Qed.
Print Assumptions actual_zero.
End DUTMemoryZeroWriteOperandActual.
