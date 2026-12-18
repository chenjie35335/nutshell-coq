From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutFixed Require Import RFPortRun CheckerRows CheckerRoutes CheckerWiring.
From NutFixed Require Import RFPortObservation RFPortProduct RFPortStorage RFPortLoadHistoryIssue
 CSRPortIssueRegisters CSRPortIssueCapture MemoryDataRequest MemoryWidthHistory
 TLBWalkLink TLBAddressJoint TLBAddressPath TLBAddressFields TLBReadMuxGeneral TLBPairedQueue.
From NutFixed Require Import MemoryPayloadWalkStep RFPortJointTokenHistory RFPortJointPageToken RFPortJointHitPins RFPortJointBusyHistory RFPortJointBusyOrigin RFPortJointBusyStep RFPortJointWindow LSUIdleHistory LSUResponseRegister.
From NutFixed Require Import MemoryPayloadWalk TLBAddressQueueMemory.
From NutFixed Require Import MemoryPayloadAccepted MemoryPayloadReceipt MemoryPayloadGeneration
 TLBWalkSource TLBAddressRunScope MemoryPayloadReference TLBAddressCanonicalFields.
From NutFixed Require Import MemoryPayloadOwner MemoryPayloadAbsent MemoryPayloadRetention.
Module MemoryPayloadConflict.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFObservation
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation check:=TLBAddressRunScope.check.
Local Notation boundary:=TLBAddressRunScope.boundary.
Local Notation ppn:=MemoryPayloadReference.page.
Local Notation pick:=MemoryPayloadReference.arm.
Local Notation slot:=MemoryPayloadReference.n.
Local Notation vpn:=TLBAddressFields.vpn_index.
Local Notation blank:=MemoryPayloadAbsent.blank.
Local Notation direct_missing:=MemoryPayloadAbsent.no_response.
Local Notation queued:=MemoryPayloadRetention.retained_read.
Local Notation fresh:=MemoryPayloadReceipt.fresh.
Local Notation launch:=TLBWalkLink.launch.
Local Notation walk:=TLBWalkLink.witness.
Local Notation start:=TLBAddressPath.start.
(* Only look up the old transaction in the exceptional path. The old
   page is identified by an actual level transition or SATP sampling. *)
Definition tier r:=if start r then 2 else if TLBAddressPath.bit r 5171%num then 1 else 0.
Definition page_input r:=if start r then Store.acc 3603%num r else Store.acc 3605%num r.
Definition coincidence l ref r:=
 (low 20 (TLBAddressFields.ppn (start r) (page_input r))=low 20 (ppn l ref) /\
  high 24 (ppn l ref)=zeros 24) /\
 match pick l ref with
 |Some a=>vpn (tier r) (Store.acc 3621%num r)=vpn (slot l) (Store.acc a ref)
 |None=>False
 end.
Definition previous l ref past:=
 match walk l ref past with
 |None=>blank l ref
 |Some(_,older)=>match launch older with
                 |None=>blank l ref
                 |Some r=>coincidence l ref r
                 end
 end.
Definition condition l ref wait terminal past:=
 if direct_missing l ref then blank l ref
 else if queued l ref (wait::terminal::MemoryPayloadGeneration.segment past)
      then high 24 (ppn l ref)=zeros 24
      else previous l ref (wait::terminal::past).
Lemma unseen past:launch past=None ->TLBWalkSource.last_request past=TLBWalkSource.NoneYet.
Proof.
 elim:past=>[|x tail IH];first by [].
 cbn [TLBWalkLink.launch TLBWalkSource.last_request]. unfold TLBWalkSource.load.
 case:(start x);first discriminate. case:(TLBAddressPath.advance x);first discriminate.
 exact IH.
Qed.
Lemma arriving l s:direct_missing l s=false -> MemoryPayloadReceipt.delivered l s.
Proof.
 unfold MemoryPayloadAbsent.no_response,MemoryPayloadReceipt.delivered.
 by case:(TLBPairedQueue.empty l s);case:(TLBReadMuxGeneral.TLBReadMuxGeneral.selected s).
Qed.
Section Runtime.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Variables (init:C.sample) (initial:C.circuit_state) (xs:seq C.sample).
Local Notation s:=(C.current_values st).
Lemma residual l past:
 CheckerRows.CheckerRows.enabled (check l) choices phase st ->
 logged choices initial xs states (s::past) ->
 (forall z,List.In z (s::past) -> TLBReadMuxGeneral.TLBReadMuxGeneral.selected z=true ->
     TLBAddressPath.bit z 4947%num=false) ->
 direct_missing l s=false ->
 (boundary l (s::past) s <->previous l s past).
Proof.
 move=> On Log Miss Arriving.
 have [_ [a [g [Key [_ [_ Address]]]]]]:=MemoryPayloadReference.issuer snap l On.
 have P:size (ppn l s)=44 by destruct l;rewrite /MemoryPayloadReference.page /TLBWalkLink.page /TLBAddressFields.ppn size_extract.
 have J:size (vpn (slot l) (Store.acc a s))=9 by destruct l;rewrite /MemoryPayloadReference.n /TLBAddressFields.vpn_index size_extract.
 unfold TLBAddressRunScope.boundary,previous.
 rewrite Address /MemoryPayloadReference.source /TLBAddressFields.ref_addr
   (TLBAddressCanonicalFields.TLBAddressCanonicalFields.page_address _ _ P J)
   (TLBAddressCanonicalFields.TLBAddressCanonicalFields.index_address _ _ P J).
 cbn [TLBAddressRunScope.physical].
 rewrite TLBWalkLink.captured.
 case W:(walk l s past)=>[[y older]|].
 - have [In High]:=MemoryPayloadOwner.reporter _ _ _ _ _ _ _ _ _ Log W (arriving _ _ Arriving).
   cbn [TLBWalkLink.from_witness]. rewrite /TLBWalkSource.response High (Miss _ In High).
   cbn [fst].
   case E:(launch older)=>[r|].
   + unfold coincidence,tier,page_input. rewrite Key.
     case A:(start r).
     * rewrite (TLBWalkLink.began _ _ E A). exact (TLBWalkSource.root_fields _ _ _ _ P).
     rewrite (TLBWalkLink.launched _ _ E A). exact (TLBWalkSource.child_fields _ _ _ _ _ P).
   rewrite (unseen _ E) /MemoryPayloadAbsent.blank Key.
   split;move=> [X Y];exact (conj (Logic.eq_sym X) (Logic.eq_sym Y)).
 rewrite /MemoryPayloadAbsent.blank Key.
 split;move=> [X Y];exact (conj (Logic.eq_sym X) (Logic.eq_sym Y)).
Qed.
Theorem cases l wait terminal past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial ->
 CheckerRows.CheckerRows.enabled (check l) choices phase st ->
 logged choices initial xs states (s::wait::terminal::past) ->
 (forall z,List.In z (s::wait::terminal::past) -> TLBReadMuxGeneral.TLBReadMuxGeneral.selected z=true ->
     TLBAddressPath.bit z 4947%num=false) ->
 (fresh l s (wait::terminal::MemoryPayloadGeneration.segment past) ->
   (boundary l (s::wait::terminal::past) s <-> high 24 (ppn l s)=zeros 24)) ->
 (boundary l (s::wait::terminal::past) s <->condition l s wait terminal past).
Proof.
 move=> Init On Log Miss Current. unfold condition.
 case M:(direct_missing l s);first exact (MemoryPayloadAbsent.absent snap l _ On M).
 case B:(queued l s (wait::terminal::MemoryPayloadGeneration.segment past));last exact (residual _ _ On Log Miss M).
 apply Current. refine (MemoryPayloadRetention.classified _ _ _ _ B).
 have [_ History]:=MemoryPayloadRetention.history _ _ _ _ _ _ Init Log.
 move=> z In. apply History. right.
 have [tail E]:=MemoryPayloadGeneration.segment_tail past.
 rewrite {1}E. exact (MemoryPayloadGeneration.include_left z
    (wait::terminal::MemoryPayloadGeneration.segment past) tail In).
Qed.
End Runtime.
Print Assumptions cases.
End MemoryPayloadConflict.
