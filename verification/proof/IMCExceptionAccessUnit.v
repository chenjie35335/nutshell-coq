From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTBitwiseFunctionSelection DUTDecoderSourceFault DUTQueueFUDecoderRoute
 DUTFUPriorityLane0 CSRExceptionCaptureFields.
From NutProof Require IMCExceptionBreakMask.
Module IMCExceptionAccessUnit.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque Store.acc TE.vtyp.

Section Capture.
Import IMCExceptionSystemCapture.IMCExceptionSystemCapture.
Context {choices phase previous inputs states} (v:edge_view choices phase previous inputs states).
Local Notation s := (lane_store v).

(* The capture multiplexer substitutes the CSR unit even if instruction
   bits alone would have selected the LSU. *)
Theorem substituted :
 is_zero(Store.acc 48497%num s)=false -> Store.acc 3347%num s=from_nat 3 3.
Proof.
 move=>Access.
 have Gate:=proj2 (DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.fault_copies v).
 rewrite (DUTDecoderSourceFault.DUTDecoderSourceFault.fault_characterization v) Access orbT in Gate.
 have [_ [_ Low]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 v.
 rewrite /DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 Gate in Low.
 change (low 3(Store.acc 49909%num s)=from_nat 3 3) in Low.
 have Q:=DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function v false.
 change (Store.acc 3347%num s=LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 48463%num s))in Q.
 rewrite Q (lane_reference_connection v 48463%num 49909%num 3 (statement 6 Logic.eq_refl)
    (field_type v 48463%num 3 Logic.eq_refl)) !fit_uint_low Low. reflexivity.
Qed.
End Capture.

Section SamePacket.
Import IMCExceptionSystemOwner.IMCExceptionSystemOwner.
Context {choices p q prev inputs states old current next}
 (capture:edge_view choices p prev inputs states)
 (ex:edge_view choices q old current next).
Local Notation s := (lane_store capture).
Local Notation d := (lane_store ex).

Theorem access_unit :
 Store.acc 7967%num d=LoCircuit.LoCircuit.fit (Fuint 3) (Store.acc 3347%num s) ->
 field_link s d 14 7664%num ->
 is_zero(Store.acc 41530%num d)=false -> Store.acc 7967%num d=from_nat 3 3.
Proof.
 move=>Unit Link Access.
 rewrite (IMCExceptionBreakMask.IMCExceptionBreakMask.access_link capture ex Link) in Access.
 by rewrite Unit (substituted capture Access).
Qed.

(* Field three is obtained from the very same captured packet.
   No exclusion of ordinary synchronous traps is required. *)
Theorem instruction_clear :
 Store.acc 48372%num s=[::false] -> field_link s d 3 7642%num ->
 is_zero(Store.acc 43130%num d)=true.
Proof.
 move=>Clear PF.
 have Raw:is_zero(Store.acc 41517%num d)=true.
 { unfold field_link in PF.
   rewrite (lane_reference_connection ex 41517%num 7990%num 1 (statement 8 Logic.eq_refl)
              (field_type ex 41517%num 1 Logic.eq_refl))
           (lane_reference_connection ex 7990%num 7642%num 1 (statement 9 Logic.eq_refl)
              (field_type ex 7990%num 1 Logic.eq_refl)) PF
           (CSRExceptionCaptureFields.CSRExceptionCaptureFields.actual_inputs capture 3 Logic.eq_refl).
   change (is_zero (LoCircuit.LoCircuit.fit (Fuint 1) (LoCircuit.LoCircuit.fit (Fuint 1) (LoCircuit.LoCircuit.fit (Fuint 1)
     (LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc 48372%num s)))))=true).
   by rewrite Clear. }
 have Value:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left
   ex 43654%num 41517%num 41543%num
   ltac:(IMCExceptionSystemBreakPage.IMCExceptionSystemBreakPage.driver) Raw.
 exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_ref_zero
   ex 43130%num 43654%num ltac:(IMCExceptionSystemBreakPage.IMCExceptionSystemBreakPage.driver) Value).
Qed.
End SamePacket.
End IMCExceptionAccessUnit.
