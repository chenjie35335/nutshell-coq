From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require IMCExceptionTrapRetiming IMCExceptionReferenceHold IMCExceptionReferenceTValHold.
Module IMCExceptionSavedInvalid.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionTrapRetiming.IMCExceptionTrapRetiming.
Local Opaque TE.vtyp Store.acc.

Theorem invalid {choices phase previous inputs states}
  (v:edge_view choices phase previous inputs states) tag :
 is_zero (Store.acc 8902%num (lane_store v))=true ->
 Store.acc 9772%num (lane_store v)=[::false] ->
 Store.acc (rreg tag) (LoCircuit.LoCircuit.next_registers (view_state v))=
   low 64 (Store.acc (rreg tag) (lane_store v)).
Proof.
 move=>Reset Inactive.
 have Quiet:IMCExceptionReferenceHold.IMCExceptionReferenceHold.ordinary (lane_store v).
 { move=>Valid. rewrite Inactive in Valid. discriminate Valid. }
 destruct tag as [k|k].
 - have [E C]:=IMCExceptionReferenceHold.IMCExceptionReferenceHold.next_hold v Reset Quiet.
   destruct k;[exact E|exact C].
 - have [S M]:=IMCExceptionReferenceTValHold.IMCExceptionReferenceTValHold.next_hold v Reset Quiet.
   destruct k;[exact S|exact M].
Qed.
End IMCExceptionSavedInvalid.
