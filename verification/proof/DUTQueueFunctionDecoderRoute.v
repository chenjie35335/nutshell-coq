From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTQueueFunctionDecoderBindings ALUWritebackPipelineContracts.
Module DUTQueueFunctionDecoderRoute.
Lemma decoded_field {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) field :
 field < 2 ->
 Store.acc (DUTQueueFunctionDecoderBindings.DUTQueueFunctionDecoderBindings.issue field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)
 (Store.acc (DUTQueueFunctionDecoderBindings.DUTQueueFunctionDecoderBindings.decoder field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intro Bound.
 have Member : List.In field DUTQueueFunctionDecoderBindings.DUTQueueFunctionDecoderBindings.fields.
 { destruct field as [|[|field]]; try (cbn in Bound; discriminate);
   cbn [DUTQueueFunctionDecoderBindings.DUTQueueFunctionDecoderBindings.fields iota List.In]; tauto. }
 have First : Store.acc (DUTQueueFunctionDecoderBindings.DUTQueueFunctionDecoderBindings.issue field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)
 (Store.acc (DUTQueueFunctionDecoderBindings.DUTQueueFunctionDecoderBindings.wire field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   - apply (DUTQueueFunctionDecoderBindings.DUTQueueFunctionDecoderBindings.statement_pending field); first exact Member.
     cbn [DUTQueueFunctionDecoderBindings.DUTQueueFunctionDecoderBindings.statements List.In]; tauto.
   - apply DUTQueueFunctionDecoderBindings.DUTQueueFunctionDecoderBindings.field_type.
     destruct field as [|[|field]]; try (cbn in Bound; discriminate); vm_compute; tauto. }
 have Second : Store.acc (DUTQueueFunctionDecoderBindings.DUTQueueFunctionDecoderBindings.wire field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)
 (Store.acc (DUTQueueFunctionDecoderBindings.DUTQueueFunctionDecoderBindings.decoder field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
   - apply (DUTQueueFunctionDecoderBindings.DUTQueueFunctionDecoderBindings.statement_pending field); first exact Member.
     cbn [DUTQueueFunctionDecoderBindings.DUTQueueFunctionDecoderBindings.statements List.In]; tauto.
   - apply DUTQueueFunctionDecoderBindings.DUTQueueFunctionDecoderBindings.field_type.
     destruct field as [|[|field]]; try (cbn in Bound; discriminate); vm_compute; tauto. }
 rewrite First Second.
 exact (ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent _ _).
Qed.
Theorem queue_input_function {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 Store.acc (if second then (2915%num) else (3346%num))
 (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)
 (Store.acc (if second then (48406%num) else (48462%num))
 (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. destruct second; [exact (decoded_field view 1 Logic.eq_refl)|exact (decoded_field view 0 Logic.eq_refl)]. Qed.
Print Assumptions queue_input_function.
End DUTQueueFunctionDecoderRoute.
