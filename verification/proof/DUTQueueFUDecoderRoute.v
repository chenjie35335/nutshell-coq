From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTQueueFUDecoderBindings ALUWritebackPipelineContracts.
Module DUTQueueFUDecoderRoute.
Lemma decoded_field {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) field :
 field < 2 ->
 Store.acc (DUTQueueFUDecoderBindings.DUTQueueFUDecoderBindings.issue field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 3)
 (Store.acc (DUTQueueFUDecoderBindings.DUTQueueFUDecoderBindings.decoder field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intro Bound.
 have Member : List.In field DUTQueueFUDecoderBindings.DUTQueueFUDecoderBindings.fields.
 { destruct field as [|[|field]]; try (cbn in Bound; discriminate);
   cbn [DUTQueueFUDecoderBindings.DUTQueueFUDecoderBindings.fields iota List.In]; tauto. }
 have First : Store.acc (DUTQueueFUDecoderBindings.DUTQueueFUDecoderBindings.issue field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 3)
 (Store.acc (DUTQueueFUDecoderBindings.DUTQueueFUDecoderBindings.wire field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   - apply (DUTQueueFUDecoderBindings.DUTQueueFUDecoderBindings.statement_pending field); first exact Member.
     cbn [DUTQueueFUDecoderBindings.DUTQueueFUDecoderBindings.statements List.In]; tauto.
   - apply DUTQueueFUDecoderBindings.DUTQueueFUDecoderBindings.field_type.
     destruct field as [|[|field]]; try (cbn in Bound; discriminate); vm_compute; tauto. }
 have Second : Store.acc (DUTQueueFUDecoderBindings.DUTQueueFUDecoderBindings.wire field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 3)
 (Store.acc (DUTQueueFUDecoderBindings.DUTQueueFUDecoderBindings.decoder field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   - apply (DUTQueueFUDecoderBindings.DUTQueueFUDecoderBindings.statement_pending field); first exact Member.
     cbn [DUTQueueFUDecoderBindings.DUTQueueFUDecoderBindings.statements List.In]; tauto.
   - apply DUTQueueFUDecoderBindings.DUTQueueFUDecoderBindings.field_type.
     destruct field as [|[|field]]; try (cbn in Bound; discriminate); vm_compute; tauto. }
 rewrite First Second.
 exact (ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent _ _).
Qed.
Theorem queue_input_function {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 Store.acc (if second then (2917%num) else (3347%num))
 (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 3)
 (Store.acc (if second then (48407%num) else (48463%num))
 (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. destruct second; [exact (decoded_field view 1 Logic.eq_refl)|exact (decoded_field view 0 Logic.eq_refl)]. Qed.
Print Assumptions queue_input_function.
End DUTQueueFUDecoderRoute.
