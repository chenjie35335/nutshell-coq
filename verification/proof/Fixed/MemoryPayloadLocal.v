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
From NutFixed Require Import MemoryPayloadConflict MemoryPayloadOwner.
Module MemoryPayloadLocal.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFObservation
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone MemoryPayloadWalkStep
 MemoryPayloadWalk LoRunPrefixSamples.LoRunPrefixSamples TLBAddressQueueMemory.TLBAddressQueueMemory
 MemoryPayloadReceipt.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation selected:=TLBReadMuxGeneral.TLBReadMuxGeneral.selected.
Local Notation lsu:=MemoryPayloadGeneration.lsu.
Local Notation segment:=MemoryPayloadGeneration.segment.
Local Notation ppn:=MemoryPayloadReference.page.
Local Notation vpn:=TLBAddressFields.vpn_index.
Local Notation depth:=MemoryPayloadReference.n.
Section Resident.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (initial:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Clear:RFJointBusyHistory.no_abort choices inputs initial.
Theorem resident xs final rest ref wait terminal past l y prev r:
 logged choices initial xs final (ref::wait::terminal::past) ->
 samples inputs=xs++rest ->
 (forall z,List.In z (ref::wait::terminal::past) ->update z ->visible z) ->
 TLBWalkLink.witness l ref (wait::terminal::segment past)=Some(y,prev) ->
 TLBWalkLink.launch prev=Some r -> lsu terminal.
Proof.
 move=> Log Split All W Started.
 have [_ Sub]:=MemoryPayloadGeneration.seen _ _ _ _ _ W.
 have [In [Act _]]:=MemoryPayloadGeneration.owner _ _ Started.
 have Found:=Sub _ In.
 have [tail E]:=MemoryPayloadGeneration.segment_tail past.
 have Recorded:List.In r (ref::wait::terminal::past).
 { right. rewrite {1}E. exact (MemoryPayloadGeneration.include_left r
       (wait::terminal::segment past) tail Found). }
 have [Busy Unit]:=MemoryPayloadOwner.visible_history choices inputs initial Init Along Clear _ _ _ Log _ Split _ Recorded (All _ Recorded Act).
 have [p [s1 [i [u [Tail [_ [P _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [w [Mid [Y [Q _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 case:Found=> [Eq|[Eq|Member]].
 - have [a [prev0 [k [v [Old [X [A Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Mid.
   have Full:samples inputs=a++k::j::i::rest by rewrite Split P Q A -!cats1 -!catA.
   rewrite -Eq Y in Busy. rewrite -Eq Y in Unit.
   have [_ Copy]:=RFJointBusyHistory.held choices inputs initial Init Along Clear a
      (j::i::rest) _ _ _ v _ _ _ w Full (MemoryWidthHistory.execute _ _ _ _ _ Old) Eval Busy.
   rewrite X. exact (Logic.eq_trans (Logic.eq_sym
      (Copy CSRPortIssueRegisters.CSRPortIssueRegisters.Unit)) Unit).
 - by rewrite Eq.
 exact (MemoryPayloadOwner.still_lsu _ _ _ _ _ _ _ Mid Member Unit).
Qed.
Theorem captured xs final rest ref wait terminal past l y prev r:
 logged choices initial xs final (ref::wait::terminal::past) ->
 samples inputs=xs++rest ->
 (forall z,List.In z (ref::wait::terminal::past) ->update z ->visible z) ->
 TLBWalkLink.witness l ref (wait::terminal::segment past)=Some(y,prev) ->
 TLBWalkLink.launch prev=Some r ->
 lsu terminal /\ Store.acc 3603%num terminal=Store.acc 3603%num r /\
 Store.acc 3621%num r=C.fit (Fuint 39) (address terminal).
Proof.
 move=> Log Split All W Started.
 have Unit:=resident _ _ _ _ _ _ _ _ _ _ _ Log Split All W Started.
 have [_ [_ [_ Captured]]]:=MemoryPayloadGeneration.source choices inputs initial Init Along Clear
    xs final rest ref wait terminal past l y prev r Log Split Unit All W Started.
 exact (conj Unit Captured).
Qed.
End Resident.
Local Notation tier:=MemoryPayloadConflict.tier.
Local Notation start:=TLBAddressPath.start.
(* The walk may be bypassed at another level. Even then, compare indices
   of the single architectural operand, without a request-wire premise. *)
Definition origin ref r:=if start r then Store.acc 21029%num ref else Store.acc 3605%num r.
Definition residual l ref r:=
 (low 20 (TLBAddressFields.ppn (start r) (origin ref r))=low 20 (ppn l ref) /\
  high 24 (ppn l ref)=zeros 24) /\
 (tier r<>depth l ->
 match MemoryPayloadReference.arm l ref with
 |Some a=>vpn (tier r) (Store.acc a ref)=vpn (depth l) (Store.acc a ref)
 |None=>False
 end).
Theorem reduce l ref r a:
 MemoryPayloadReference.arm l ref=Some a ->
 Store.acc 21029%num ref=Store.acc 3603%num r ->
 Store.acc 3621%num r=C.fit (Fuint 39) (Store.acc a ref) ->
 (MemoryPayloadConflict.coincidence l ref r <-> residual l ref r).
Proof.
 move=> Arm Sat VA.
 have K:tier r = 2 \/ tier r = 1 \/ tier r = 0.
 { rewrite /MemoryPayloadConflict.tier. case:(start r);first by left.
   exact (lower_case (TLBAddressPath.bit r 5171%num)). }
 have Fit:vpn (tier r) (C.fit (Fuint 39) (Store.acc a ref))=vpn (tier r) (Store.acc a ref).
 { by rewrite -!(TLBAddressFields.displaced _ _ K) CheckerWiring.fitted_twice. }
 rewrite /MemoryPayloadConflict.coincidence /residual /origin Sat /MemoryPayloadConflict.page_input Arm VA Fit.
 split.
 - by move=> [Page Index];split.
 move=> [Page Index]. split;first exact Page.
 case:(boolP (tier r == depth l))=> [/eqP Eq|/eqP Diff];last exact (Index Diff).
 by rewrite Eq.
Qed.
Print Assumptions captured.
Print Assumptions reduce.
End MemoryPayloadLocal.
