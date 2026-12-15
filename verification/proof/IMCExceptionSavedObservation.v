From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMCExceptionTrapRetiming IMCExceptionDelayedCSR IMCExceptionReferenceEvent.
Module IMCExceptionSavedObservation.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionTrapRetiming.IMCExceptionTrapRetiming.
Import IMCExceptionReferenceEvent.IMCExceptionReferenceMachine.
Import IMCExceptionEventComparison.IMCExceptionEventComparison.
Local Opaque TE.vtyp.
Definition saved_pair {choices phase prev inputs states}
 (v:edge_view choices phase prev inputs states) : Prop :=
 forall k, paired (Machine k) (lane_store v) (LoCircuit.LoCircuit.next_registers (view_state v)).

Theorem saved_observation {choices phase prev inputs states}
 (obs:edge_view choices phase prev inputs states) :
 saved_pair obs ->
 is_zero (Store.acc 8902%num (lane_store obs))=true ->
 original MCause choices phase states /\ original MEPC choices phase states.
Proof.
 move=>Pair Reset.
 have PC:=Pair DUTMTrapCSRBindings.DUTMTrapCSRBindings.MEPC.
 have Code:=Pair DUTMTrapCSRBindings.DUTMTrapCSRBindings.MCause.
 have RefPC:=next_output obs DUTMTrapCSRBindings.DUTMTrapCSRBindings.MEPC Reset.
 have RefCode:=next_output obs DUTMTrapCSRBindings.DUTMTrapCSRBindings.MCause Reset.
 change (Store.acc 41884%num (lane_store obs)=low 64 (Store.acc 9667%num
   (LoCircuit.LoCircuit.next_registers (view_state obs)))) in Code.
 change (Store.acc 41886%num (lane_store obs)=low 64 (Store.acc 9669%num
   (LoCircuit.LoCircuit.next_registers (view_state obs)))) in PC.
 change (Store.acc 9667%num (LoCircuit.LoCircuit.next_registers (view_state obs))=Store.acc 8984%num (lane_store obs)) in RefCode.
 change (Store.acc 9669%num (LoCircuit.LoCircuit.next_registers (view_state obs))=Store.acc 8987%num (lane_store obs)) in RefPC.
 split.
 - apply (IMCExceptionDelayedCSR.IMCExceptionDelayedCSR.from_delayed obs MCause
     ltac:(right;right;left;reflexivity)).
   change (low 64 (Store.acc 41884%num (lane_store obs))=Store.acc 8984%num (lane_store obs)).
   by rewrite Code RefCode (IMCExceptionReferenceEvent.IMCExceptionReferenceEvent.wire
     obs 28 8984%num 9818%num Logic.eq_refl Logic.eq_refl Logic.eq_refl) !(low_low _ (leqnn 64)).
 - apply (IMCExceptionDelayedCSR.IMCExceptionDelayedCSR.from_delayed obs MEPC
     ltac:(right;right;right;left;reflexivity)).
   change (low 64 (Store.acc 41886%num (lane_store obs))=Store.acc 8987%num (lane_store obs)).
   by rewrite PC RefPC (IMCExceptionReferenceEvent.IMCExceptionReferenceEvent.wire
     obs 32 8987%num 9820%num Logic.eq_refl Logic.eq_refl Logic.eq_refl) !(low_low _ (leqnn 64)).
Qed.
End IMCExceptionSavedObservation.
