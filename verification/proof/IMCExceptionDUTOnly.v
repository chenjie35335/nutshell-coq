From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendIMCLegalStrictJointRun IMStrictLinkedCheckerWindow DUTLSUIMCLegalIdleStrictRun.
From NutProof Require IMCExceptionDUTOnlyRows IMCExceptionAccessSite IMCExceptionSystemMemoryRun IMCExceptionWriteback IMCExceptionReferenceFaultKey
 IMCExceptionSystemMemoryAligned IMCExceptionCapturedOwner IMCExceptionStatusRun IMCExceptionReferenceCompressedLegal.
Module IMCExceptionDUTOnly.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionDUTOnlyRows.IMCExceptionDUTOnlyRows.
Import IMCExceptionSystemMemoryRow.IMCExceptionSystemMemoryRow.
Import IMCExceptionSystemMemoryAligned.IMCExceptionSystemMemoryAligned.
Import IMCExceptionSystemFrontendRun.IMCExceptionSystemFrontendRun.
Import IMCExceptionFaultOwnerCommit.IMCExceptionFaultOwnerCommit.
Import IMCExceptionSystemSlot.IMCExceptionSystemSlot.
Import IMCExceptionAccessSite.IMCExceptionAccessSite.
Import CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.
Local Opaque lo_module_0_stmts TE.vtyp Store.acc LoFormalCircuit.LoFormalCircuit.eval_module.

Definition corresponding op := match op with
 | CLW | CLWSP=>LW | CLD | CLDSP=>LD | CSW | CSWSP=>SW | CSD | CSDSP=>SD end.

Definition compressed_misalignment (d r:Store.t) :=
 exists op,CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op (Store.acc 9773%num r) /\
   IMCExceptionReferenceCompressedRaw.IMCExceptionReferenceCompressedRaw.legal_memory op (Store.acc 9773%num r) /\
   is_zero(Store.acc (guard op) r)=false /\
   Store.acc 7966%num d=from_nat 7(function op) /\
   let n:=width_code (corresponding op) in low n(Store.acc 44957%num d)<>zeros n.

Lemma contradiction_flags (d:Store.t) :
 (Store.acc 44971%num d=[::true] \/ Store.acc 44972%num d=[::true]) ->
 Store.acc 44972%num d=[::false] /\ Store.acc 44971%num d=[::false] -> False.
Proof. move=>[A|B] [L S];[by rewrite A in S|by rewrite B in L]. Qed.

Lemma compressed_fault {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states)
 {p old input result} (obs:edge_view choices p old input result) :
 let ref:=lane_store obs in
 Store.acc 9626%num ref=[::true;true] -> is_zero(Store.acc 9772%num ref)=false ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 9773%num ref) ->
 Store.acc 44938%num(lane_store view)=zeros 3 ->
 (Store.acc 44971%num(lane_store view)=[::true] \/ Store.acc 44972%num(lane_store view)=[::true]) ->
 compressed_word (Store.acc 9773%num ref)(Store.acc 7966%num(lane_store view)) ->
 compressed_misalignment (lane_store view) ref.
Proof.
 move=>ref Machine Valid Legal Idle Fault [op [Pattern Fn]]. exists op. split;first exact Pattern.
 split;first exact(IMCExceptionReferenceCompressedLegal.IMCExceptionReferenceCompressedLegal.legal_memory_of_pattern
    op _ Legal Pattern).
 split;first exact(IMCExceptionReferenceCompressedLegal.IMCExceptionReferenceCompressedLegal.raw_active
    obs op Machine Valid Legal Pattern).
 split;first exact Fn.
 move=>n Aligned. apply(contradiction_flags _ Fault).
 apply(ordinary_clear view (corresponding op) ltac:(destruct op;exact I) Idle);last exact Aligned.
 destruct op;exact Fn.
Qed.

Definition ordinary_alignment (d r:Store.t) :=
 forall i,memory i ->
 IMCExceptionReferenceFaultKey.IMCExceptionReferenceFaultKey.source_pattern i (Store.acc 9773%num r) ->
 low (width_code i)(Store.acc 44957%num d)=zeros (width_code i).
Definition terminal_edge choices samples initial (a b:point choices):Prop :=
 let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples in
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole a b /\
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle (cycle choices b))
  1 [::lo_module_0] 0%num [::] (states choices a) (inputs choices b) false=Some (states choices b).

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.
Hypothesis Startup:IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole.
Local Notation run := (LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole).
Local Notation step := (terminal_edge choices samples initial).

(* The incoming access fault is a separate case because its CSR decode
   can replace any fetched opcode. With that bit clear, the actual legal
   CSR and LSU decoders suffice to enumerate every remaining case. *)
Theorem cases_input ex before after records :
 run ex records -> step ex before -> step before after ->
 ((forall i,memory i -> is_zero(Store.acc(key i)(wires after))=false ->
    is_zero(Store.acc 14810%num(wires after))=true ->
    IMCExceptionWriteback.IMCExceptionWriteback.fault_owner(wires ex) ->
    is_zero(Store.acc 41530%num(wires ex))=false) \/
  ordinary_alignment (wires ex) (wires after)) -> wb_event before=true ->
 is_zero(Store.acc 9772%num(wires after))=false ->
 is_zero(Store.acc 14810%num(wires after))=true ->
 access_site ex \/ (Store.acc 7967%num(wires ex)=from_nat 3 1 /\ compressed_misalignment (wires ex) (wires after)).
Proof.
 move=>Run [L0 E0] [L1 E1] Prior WB Valid Quiet.
 case Access:(is_zero(Store.acc 41530%num(wires ex)));last first.
 { left. exact(proj1(witness choices samples initial ex before after records Init Run L0 L1 Valid Access)). }
 right.
 have Past:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run L0 E0.
 have Check:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Past L1 E1.
 have Machine:=IMCExceptionStatusRun.IMCExceptionStatusRun.reference_machine choices samples initial Init Legal Startup
   after _ Check ltac:(destruct L1;reflexivity).
 have [_ Ref]:=FrontendIMCLegalStrictJointRun.FrontendIMCLegalStrictJointRun.valid_imc_at_point
   choices reset_sample initial whole Init Legal after _ Check.
 have [owner [_ [_ [Slot _]]]]:=IMCExceptionSystemBreakRun.IMCExceptionSystemBreakRun.observed_packet
   choices initial whole ex before after L0 L1 Valid.
 have [id [source [Reached [Capture Packet]]]]:=IMCExceptionReachedPacket.IMCExceptionReachedPacket.reached
   choices samples initial Init ex records owner Run Slot.
 destruct Capture as [prev [input [st [origins [v [_ [Same _]]]]]]]. subst source.
 have [_ [_ Fields]]:=Packet.
 have Clear:=frontend_clear_at choices samples initial Init Legal id prev input st v Reached
   (access_at v (actual choices ex) (Fields 14 Logic.eq_refl) Access).
 have [middle _]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L0.
 have [obs [O _]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L1.
 have Code:Store.acc 9773%num(wires after)=low 32(Store.acc 7678%num(wires ex)).
 { have Commit:Store.acc 9772%num(lane_store obs)=[::true].
   { unfold wires in Valid. rewrite -O (commit_slot (actual choices ex) middle obs) in Valid.
     rewrite (commit_slot (actual choices ex) middle obs).
     exact(IMCExceptionSystemBreakPage.IMCExceptionSystemBreakPage.valid_bit _ Valid). }
   have [_ [_ [Word _]]]:=slot (actual choices ex) middle obs Commit. by rewrite /wires -O. }
 have [_ [_ [_ [Fault _]]]]:=IMCExceptionCapturedOwner.IMCExceptionCapturedOwner.recovered
   choices reset_sample initial whole Init Legal Startup ex before records Run L0 WB.
 have Saved:=Fault.
 destruct Fault as [[FU Mis]|[CSR _]];last first.
 { exfalso. exact(csr_raises v (actual choices ex) (actual choices after) Packet Code (Ref Valid)
     Clear CSR Machine Valid Quiet). }
 have Idle:=DUTLSUIMCLegalIdleStrictRun.DUTLSUIMCLegalIdleStrictRun.actual_idle
   choices reset_sample initial whole Init Legal ex records Run.
 have Rows:=lsu_rows v (actual choices ex) (actual choices after) Packet Code (Ref Valid) FU.
 destruct Rows as [Byte|[[i [Mem Pattern]]|Compressed]].
 - exfalso. exact(contradiction_flags _ Mis (byte_clear (actual choices ex) Idle Byte)).
 - have Key:=IMCExceptionReferenceFaultKey.IMCExceptionReferenceFaultKey.active (actual choices after) i Machine Valid Pattern.
   destruct Prior as [Prior|Aligned];last first.
   { have Fn:=IMCExceptionSystemMemoryRun.IMCExceptionSystemMemoryRun.key_function
       choices samples initial Init ex before after records i Run L0 L1 Key Mem FU.
     have Off:=ordinary_clear (actual choices ex) i Mem Idle Fn (Aligned i Mem Pattern).
     exact(False_rect _ (contradiction_flags _ Mis Off)). }
   have On:=Prior i Mem Key Quiet Saved.
   by rewrite Access in On.
 - split;first exact FU. exact(compressed_fault (actual choices ex) (actual choices after) Machine Valid (Ref Valid) Idle Mis Compressed).
Qed.
End Run.
End IMCExceptionDUTOnly.
