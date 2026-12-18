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
From NutFixed Require Import MemoryPayloadOwner.
Module MemoryPayloadRead.
Import MemoryPayloadOwner.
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
Section Links.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (initial:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Clear:RFJointBusyHistory.no_abort choices inputs initial.
Context {p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Variables (xs rest:seq C.sample) (past:seq Store.t).
Local Notation ref:=(lane_store u).
Local Notation wait:=(lane_store w).
Local Notation terminal:=(lane_store v).
Local Notation prior:=(wait::terminal::past).
Local Notation span:=(wait::terminal::segment past).
Hypothesis Log:logged choices initial xs s2 (ref::prior).
Hypothesis Split:samples inputs=xs++rest.

Hypothesis Started:forall z,List.In z (ref::prior) -> update z -> visible z.
Hypothesis Miss:forall z,List.In z (ref::prior) -> selected z=true -> TLBAddressPath.bit z 4947%num=false.
Hypothesis Satp:CSRPortData.CSRPortData.read ref 11069%num=CSRPortData.CSRPortData.read terminal 76565%num.
Lemma reference:Store.acc 21029%num ref=Store.acc 3603%num terminal.
Proof.
 have V:=CSRPortPhysical.CSRPortPhysical.current (RFStorage.snapshot u) CSRPortPhysical.CSRPortPhysical.RSatp.
 exact (Logic.eq_trans V (Logic.eq_trans Satp (Logic.eq_sym (RFJointHitPins.satp (RFStorage.snapshot v))))).
Qed.
Theorem current l: fresh l ref span ->
 (Store.acc (TLBPairedQueue.addr_out l) ref=
    TLBAddressFields.ref_addr (ppn l ref) (vpn (depth l) (address terminal)) <->
    high 24 (ppn l ref)=zeros 24).
Proof.
 move=> Fresh.
 have Unit:=resident choices inputs initial Init Along Clear _ _ _ _ _ _ _ _ Log Split Started Fresh.
 have [y [prev [r [before [D [W [Scan Route]]]]]]]:=provenance _ _ _ Fresh.
 have [previous [Dest [Prev [Root VA]]]]:=MemoryPayloadGeneration.source
    choices inputs initial Init Along Clear xs s2 rest ref wait terminal past l y prev r
    Log Split Unit Started W (launched prev r before Scan).
 have [In Read]:=reporter _ _ _ _ _ _ _ _ _ Log Dest D.
 have Walk:=Miss _ In Read.
 destruct l.
 - move/andP:Route=>[/andP[Start Saved] /eqP Bit].
   have Result:=MemoryPayloadOwner.below choices inputs initial Init v w u xs past Log Level2 Level1 y prev r before previous W Scan Dest Read Walk Prev VA (negbTE Start) Saved.
   rewrite Bit in Result. exact Result.
 - move/andP:Route=>[/andP[Start Saved] /eqP Bit].
   have Result:=MemoryPayloadOwner.below choices inputs initial Init v w u xs past Log Level1 Level0 y prev r before previous W Scan Dest Read Walk Prev VA (negbTE Start) Saved.
   rewrite Bit in Result. exact Result.
 have P:size (ppn Level0 ref)=44 by rewrite /MemoryPayloadReference.page /TLBAddressFields.ppn size_extract.
 have I:size (vpn 2 (address terminal))=9 by rewrite /TLBAddressFields.vpn_index size_extract.
 have Begin:TLBAddressPath.start r=true:=Route.
 refine (iff_trans (TLBWalkLink.first_level _ _ _ _ _ _ _ Init Log Level0 r y previous _ _
    Dest Read Walk Prev Begin P I) _).
 have Sat:=Logic.eq_sym (Logic.eq_trans reference Root).
 rewrite Sat. split;first by move=> [[_ Hi] _].
 move=> Hi. split;first exact (conj Logic.eq_refl Hi).
 by rewrite VA -!(TLBAddressFields.displaced _ 2 (or_introl Logic.eq_refl)) CheckerWiring.fitted_twice.
Qed.
End Links.
Print Assumptions current.
End MemoryPayloadRead.
