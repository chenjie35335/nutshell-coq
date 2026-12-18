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
Module MemoryPayloadOwner.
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
Lemma deposited choices initial xs states stores:
 logged choices initial xs states stores ->forall y,List.In y stores ->
 forall l,TLBPairedQueue.accepted l y -> selected y=true.
Proof.
 move=> Log. induction Log as [|p prev tail i next st Log IH Eval Root].
 - move=> y In. contradiction.
 move=> y [E|In] l On;last exact (IH _ In _ On).
 subst y. have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. injection Root as Same. subst st.
 exact (MemoryPayloadAccepted.from_queue (RFStorage.snapshot v) _ On).
Qed.
Lemma reporter choices initial xs states ref past y earlier l:
 logged choices initial xs states (ref::past) ->
 TLBWalkLink.witness l ref past=Some(y,earlier) ->
 delivered l ref -> List.In y (ref::past) /\ selected y=true.
Proof.
 move=> Log W D.
 have [E K]:=witnessed _ _ _ _ _ W.
 unfold delivered in D.
 case A:(TLBPairedQueue.empty l ref) in K D.
 - subst y. split;first by left. exact D.
 have In:List.In y (ref::past).
 { right. rewrite /gap A -catA in E.
   rewrite {1}E. clear E.
   elim:(offset (TLBPairedQueue.accepted l) past)=>[|z zs IH];first by left. by right. }
 exact (conj In (deposited _ _ _ _ _ Log _ In _ K)).
Qed.
Lemma still_lsu choices start xs final terminal past r:
 logged choices start xs final (terminal::past) ->
 List.In r (segment past) -> lsu r -> lsu terminal.
Proof.
 revert xs final terminal. induction past as [|x past IH];move=> xs final terminal Log Member Active.
 - contradiction.
 cbn [MemoryPayloadGeneration.segment] in Member.
 case Keep:(MemoryPayloadGeneration.retained x) in Member;last contradiction.
 have [p [s1 [i [w [Tail [Y _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [v [_ [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 subst x terminal.
 have /andP[Q _]:=Keep.
 have Same:Store.acc 8367%num (lane_store w)=Store.acc 8367%num (lane_store v):=
   proj1 (CSRPortIssueCapture.CSRPortIssueCapture.locked v w) Q CSRPortIssueRegisters.CSRPortIssueRegisters.Unit.
 unfold MemoryPayloadGeneration.lsu. rewrite Same.
 case:Member=> [E|In];first by rewrite E.
 exact (IH _ _ _ Tail In Active).
Qed.
Section Resident.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (initial:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Clear:RFJointBusyHistory.no_abort choices inputs initial.
Local Notation pending:=RFJointBusyOrigin.pending.
Lemma visible_history xs final stores:
 logged choices initial xs final stores ->forall rest,samples inputs=xs++rest ->
 forall z,List.In z stores -> visible z -> pending z /\ lsu z.
Proof.
 move=> Log. induction Log as [|p prev tail i next st Log IH Eval Root].
 - move=> rest Split z In. contradiction.
 move=> rest Split z In Act.
 have Full:samples inputs=p++i::rest by rewrite Split -cats1 -catA.
 case:In=>[E|In];last exact (IH _ Full _ In Act).
 subst z. have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. injection Root as Same. subst st.
 have Exec:=MemoryWidthHistory.execute _ _ _ _ _ Log.
 have Next:pending (lane_store v).
 { unfold RFJointBusyOrigin.pending.
   rewrite (RFJointTokenHistory.translating choices _ initial Init _ _ _ _ _ v
       Exec (proj1 Act) (proj2 Act)). discriminate. }
 exact (conj Next (proj2 (RFJointBusyHistory.seen choices inputs initial Init Along Clear
   _ _ _ _ _ _ v Full Exec Next))).
Qed.
Theorem resident xs final rest ref wait terminal past l:
 logged choices initial xs final (ref::wait::terminal::past) ->
 samples inputs=xs++rest ->
 (forall z,List.In z (ref::wait::terminal::past) ->update z ->visible z) ->
 fresh l ref (wait::terminal::segment past) -> lsu terminal.
Proof.
 move=> Log Split All Fresh.
 have [y [prev [r [before [D [W [Scan Route]]]]]]]:=provenance _ _ _ Fresh.
 have [_ Sub]:=MemoryPayloadGeneration.seen _ _ _ _ _ W.
 have [In [Act _]]:=MemoryPayloadGeneration.owner _ _ (launched _ _ _ Scan).
 have Found:=Sub _ In.
 have [tail E]:=MemoryPayloadGeneration.segment_tail past.
 have Recorded:List.In r (ref::wait::terminal::past).
 { right. rewrite {1}E. exact (MemoryPayloadGeneration.include_left r
       (wait::terminal::segment past) tail Found). }
 have [Busy Unit]:=visible_history _ _ _ Log _ Split _ Recorded (All _ Recorded Act).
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
 exact (still_lsu _ _ _ _ _ _ _ Mid Member Unit).
Qed.
End Resident.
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
Hypothesis Satp:CSRPortStored.CSRPortStored.prior CSRPortPhysical.CSRPortPhysical.RSatp p1 (Some s0) s1.
Hypothesis Live:CSRPortData.CSRPortData.active ref 11610%num=true.
Hypothesis Eval:R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2.
Lemma below l parent y prev r before previous :
 TLBWalkLink.witness l ref span=Some(y,prev) ->
 scan update prev=Some(r,before) ->
 TLBWalkLink.witness l ref prior=Some(y,previous) ->
 selected y=true ->TLBAddressPath.bit y 4947%num=false ->
 TLBWalkLink.launch previous=Some r ->
 Store.acc 3621%num r=C.fit (Fuint 39) (address terminal) ->
 TLBAddressPath.start r=false ->
 MemoryPayloadReceipt.retained parent ref (gap l ref span y++offset update prev) r ->
 let n:=if TLBAddressPath.bit r 5171%num then 1 else 0 in
 (Store.acc (TLBPairedQueue.addr_out l) ref=
    TLBAddressFields.ref_addr (TLBWalkLink.page parent ref) (vpn n (address terminal)) <->
    high 24 (TLBWalkLink.page parent ref)=zeros 24).
Proof.
 move=> Found Up Dest Read Walk Prev VA Begin Saved n.
 have [tail E]:=MemoryPayloadGeneration.segment_tail past.
 have Parent:TLBWalkLink.witness parent ref prior=Some(r,before++tail).
 { rewrite {1}E. exact (MemoryPayloadReceipt.child _ _ _ _ _ _ _ _ Found Up Saved tail). }
 have Open:delivered parent ref.
 { have /andP[/andP[H _] _]:=Saved. apply/orP;left;exact H. }
 have [_ Sel]:=reporter _ _ _ _ _ _ _ _ _ Log Parent Open.
 have I:size (vpn n (address terminal))=9:=lower (TLBAddressPath.bit r 5171%num) (address terminal).
 refine (iff_trans (TLBWalkLink.linked _ _ _ _ _ _ _ Init Log parent l r _ y _ _
   Parent Sel Dest Read Walk Prev Begin I) _).
 split;first by move=> [Hi _].
 move=> Hi. split;first exact Hi.
 have K:=lower_case (TLBAddressPath.bit r 5171%num).
 unfold n. by rewrite VA -!(TLBAddressFields.displaced _ _ K) CheckerWiring.fitted_twice.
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
   have Result:=below Level2 Level1 y prev r before previous W Scan Dest Read Walk Prev VA (negbTE Start) Saved.
   rewrite Bit in Result. exact Result.
 - move/andP:Route=>[/andP[Start Saved] /eqP Bit].
   have Result:=below Level1 Level0 y prev r before previous W Scan Dest Read Walk Prev VA (negbTE Start) Saved.
   rewrite Bit in Result. exact Result.
 have P:size (ppn Level0 ref)=44 by rewrite /MemoryPayloadReference.page /TLBAddressFields.ppn size_extract.
 have I:size (vpn 2 (address terminal))=9 by rewrite /TLBAddressFields.vpn_index size_extract.
 have Begin:TLBAddressPath.start r=true:=Route.
 refine (iff_trans (TLBWalkLink.first_level _ _ _ _ _ _ _ Init Log Level0 r y previous _ _
    Dest Read Walk Prev Begin P I) _).
 have Sat:=Logic.eq_sym (Logic.eq_trans (TLBAddressOverlap.reference_satp v w u Satp Live Eval) Root).
 rewrite Sat. split;first by move=> [[_ Hi] _].
 move=> Hi. split;first exact (conj Logic.eq_refl Hi).
 by rewrite VA -!(TLBAddressFields.displaced _ 2 (or_introl Logic.eq_refl)) CheckerWiring.fitted_twice.
Qed.
End Links.
Print Assumptions current.
End MemoryPayloadOwner.
