From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ActualFlatEdgeView ReferenceMscratchReadMath ReferenceMscratchReadClones.
Module ReferenceMscratchReadValues.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Theorem actual_read_values {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 Store.acc (15513%num) (C.current_values (V.view_state view))=from_nat 12 832 ->
 let value:=ReferenceMscratchReadMath.ReferenceMscratchReadMath.read_value
 (Store.acc (14551%num) (C.current_values (V.view_state view)))
 (Store.acc (14660%num) (C.current_values (V.view_state view))) in
 Store.acc (21956%num) (C.current_values (V.view_state view))=value /\
 Store.acc (21686%num) (C.current_values (V.view_state view))=value /\
 Store.acc (21409%num) (C.current_values (V.view_state view))=value /\
 Store.acc (21139%num) (C.current_values (V.view_state view))=value.
Proof.
 move=> Address.
 have Read:=ReferenceMscratchReadMath.ReferenceMscratchReadMath.actual_csrrci_read view Address.
 have [A [B D]]:=ReferenceMscratchReadClones.ReferenceMscratchReadClones.actual_reads_equal view.
 split; first exact Read. split; first by rewrite -A. split; first by rewrite -B. by rewrite -D.
Qed.
Print Assumptions actual_read_values.
End ReferenceMscratchReadValues.
