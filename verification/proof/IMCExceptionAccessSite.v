From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendPCTransport DUTInstructionAccessFault.
From NutProof Require IMCExceptionSystemFrontendRun IMCExceptionReachedPacket IMCExceptionSystemBreakRun.
Module IMCExceptionAccessSite.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Local Opaque lo_module_0_stmts TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module Store.acc.

Lemma decoder_pc {choices p old inputs states} (view:edge_view choices p old inputs states) :
 Store.acc 48389%num (lane_store view)=low 39 (Store.acc 3387%num (lane_store view)).
Proof.
 have At:=FrontendPCTransport.FrontendPCTransport.reference view 48389%num 46482%num
   ltac:(cbn[FrontendPCBindings.FrontendPCBindings.route_statements List.In];tauto)
   ltac:(cbn[FrontendPCBindings.FrontendPCBindings.typed_fields List.In];tauto).
 have Parent:=FrontendPCTransport.FrontendPCTransport.reference view 46482%num 46310%num
   ltac:(cbn[FrontendPCBindings.FrontendPCBindings.route_statements List.In];tauto)
   ltac:(cbn[FrontendPCBindings.FrontendPCBindings.typed_fields List.In];tauto).
 by rewrite At Parent (FrontendPCTransport.FrontendPCTransport.decoder_input_pc view)
    !fit_uint_low !(low_low _ (leqnn 39)).
Qed.

Definition access_site {choices} (ex:point choices) :=
 is_zero(Store.acc 41530%num(wires ex))=false /\
 is_zero(extract 38 32(Store.acc 7676%num(wires ex)))=false.

(* Both the PC and the carried access-fault bit originate in one packet.
   Virtual memory is tested at this historical capture, not at the final
   checker. No restriction on branch targets is added. *)
Theorem witness choices samples initial ex before after records :
 let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples in
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
   1 [::lo_module_0] 0%num [::] [::] (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole) true=Some initial ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records ->
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole ex before ->
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 9772%num(wires after))=false ->
 is_zero(Store.acc 41530%num(wires ex))=false ->
 access_site ex /\ exists id source,
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole id source /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices id false source /\
 Store.acc 48389%num source=Store.acc 7676%num(wires ex) /\ is_zero(Store.acc 48350%num source)=true.
Proof.
 move=>whole Init Run L0 L1 Valid Access.
 have [owner [_ [_ [Slot _]]]]:=IMCExceptionSystemBreakRun.IMCExceptionSystemBreakRun.observed_packet
    choices initial whole ex before after L0 L1 Valid.
 have [id [source [Reached [Capture [PC [_ [_ Fields]]]]]]]:=
    IMCExceptionReachedPacket.IMCExceptionReachedPacket.reached_with_pc choices samples initial Init ex records owner Run Slot.
 have Saved:=Capture.
 destruct Capture as [older [inputs [st [origins [capture [Past [Same Issued]]]]]]]. subst source.
 have Alias:=IMCExceptionSystemFrontendRun.IMCExceptionSystemFrontendRun.access_link
    capture (actual choices ex) (Fields 14 Logic.eq_refl).
 have Address:Store.acc 48389%num(lane_store capture)=Store.acc 7676%num(wires ex) by rewrite (decoder_pc capture) PC.
 have On:=Access. unfold wires in On.
 rewrite Alias (DUTInstructionAccessFault.DUTInstructionAccessFault.access_fault_characterization capture) Address in On.
 have Site:is_zero(extract 38 32(Store.acc 7676%num(wires ex)))=false /\
            is_zero(Store.acc 48350%num(lane_store capture))=true.
 { case:(is_zero(extract 38 32(Store.acc 7676%num(wires ex)))) in On|-*;
   case:(is_zero(Store.acc 48350%num(lane_store capture))) in On|-*;try discriminate On;by split. }
 split;first exact(conj Access (proj1 Site)). exists id,(lane_store capture).
 exact(conj Reached (conj Saved (conj Address (proj2 Site)))).
Qed.
End IMCExceptionAccessSite.
