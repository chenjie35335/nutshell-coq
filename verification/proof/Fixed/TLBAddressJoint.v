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
From NutFixed Require Import ActualEdgeSnapshot CheckerSnapshot ForwardNodes
 RFPortJointHitRegisters RFPortJointHitPins MemoryDataRequest CSRPortIFUWalkGate
 CSRPortIFUFlags CSRPortIFUSatpHold.
Module TLBAddressResident.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortIFUFlags.CSRPortIFUFlags RFJointHitRegisters RFJointHitPins.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Definition effective s:=C.fit (Fuint 39)
 (LoFirrtl.addB_ext (C.fit (Fuint 64) (Store.acc 7574%num s)) (C.fit (Fuint 64) (Store.acc 7570%num s))).
Lemma p104:chain S.table S.base CheckerWiring.regs 39 104%num 103%num [::102827].
Proof. vm_compute;reflexivity. Qed.
Section Pair.
Context {choices p0 p1 prev i0 s0 i1 s1}
 (v:edge_view choices p0 prev i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Theorem satp_hold : is_zero (Store.acc 1297%num x)=true -> Store.acc 8367%num x=from_nat 3 1 ->
 Store.acc 3603%num y=Store.acc 3603%num x.
Proof.
 move=> Warm Unit.
 have Reset:=proj1 (CSRPortIFUWalkGate.CSRPortIFUWalkGate.gates v Warm Unit).
 have Off:hit x 76041%num=false.
 { have N:=CSRPortIFUWalkGate.CSRPortIFUWalkGate.inactive v Unit.
   rewrite /hit. move:N. generalize (Store.acc 76041%num x). by move=>[|[|] xs]. }
 have No:hit x 78529%num=false.
 { unfold hit. rewrite (g78529 v) /hit (g79255 v) /hit (g79257 v) Off. reflexivity. }
 have Z:hit x 79019%num=false by rewrite /hit (g79019 v) No.
 have Silent:is_zero (Store.acc 79235%num x)=true by rewrite (g79235 v) Z.
 have Keep:=CSRPortIFUSatpHold.CSRPortIFUSatpHold.preserve v w Reset Silent.
 unfold lane_store in Keep |- *.
 by rewrite (satp (ActualEdgeSnapshot.snap w)) (satp snap) Keep CheckerWiring.fitted_twice.
Qed.
Lemma virtual_hold : Store.acc 80196%num x=[::false] ->
 Store.acc 3621%num y=Store.acc 3621%num x.
Proof. move=> No. exact (kept3621 v w (proj1 (locked snap No))). Qed.
Theorem capture: Store.acc 80153%num x=zeros 3 -> is_zero (Store.acc 3726%num x)=false ->
 Store.acc 3621%num y=effective x.
Proof.
 move=> Idle On.
 have [_ P]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _
  (S.nodes snap _ _ (ForwardNodes.ForwardNodes.find_member _ m3563)) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux
  !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in P.
 cbn [LoFirrtl.type_of_fexpr] in P.
 have Q:=carry w Address _ (view_root v).
 rewrite (next v Address) /body /width ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref /reg in Q.
 have EA:=MemoryDataRequest.MemoryDataRequest.idle_request_address v Idle.
 unfold lane_store in On,Q,EA |- *.
 rewrite (wire snap _ _ t104) (wire snap _ _ t3564) On in P.
 rewrite (path_value (ActualEdgeSnapshot.snap w) _ _ _ _ p3621) Q P.
 change (C.fit (Fuint 39) (C.fit (Fuint 39) (C.fit (Fuint 39)
  (zext 0 (Store.acc 104%num (C.current_values (view_state v))))))=effective x).
 by rewrite zext0 (path_value snap _ _ _ _ p104) EA !CheckerWiring.fitted_twice.
Qed.
End Pair.
Print Assumptions capture.
Print Assumptions satp_hold.
End TLBAddressResident.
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
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortJoint RFPortPaired DUTAdd64Cone.
From NutFixed Require Import RFPortForwardOperands RFPortForwardHazard RFPortForwardIssue RFPortForwardLedger RFPortForwardSchedule RFPortCSRHistory.
From NutFixed Require Import RFPortForwardBank ForwardNodes.
From NutFixed Require Import RFPortJointBus RFPortJointImmValue RFPortJointImmPacket.
From NutFixed Require RFPortCSRRight RFPortCSRInputs CSRPortDecoderPaths CSRPortOpcode
 CSRPortQueueRead CSRPortQueuePush CSRPortQueueOrigin.
From NutFixed Require Import RFPortJointImmOwner RFPortLoadHistoryIssue RFPortLoadHistoryOffset
 RFPortLoadReference RFPortLoadHistoryLow RFPortJointOperands RFPortJointCycle RFPortLoadISAName.
From NutFixed Require Import RFPortJointLoadIssue MemoryDataRequest
  RFPortJointHitPins CSRPortData CSRPortPhysical CSRPortStored CSRPortPCWarm ActualEdgeSnapshot.
Module TLBAddressOverlap.
Import RFJointLoadIssue.
Import RFJointImmOwner CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Import RFLoadOffset ReferenceLoads.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Lemma full_immediate choices init start xs final u w newer x older :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (u::w::newer++x::older) ->
 RFJointImmOwner.source u older ->
 C.fit (Fuint 64) (Store.acc 7570%num x)=Store.acc 52564%num u.
Proof.
 move=> Init Log [Live [stalls [issue [tail [Eq [Pulse [NZ [Inst Mode]]]]]]]].
 subst older.
 have [a [b [c [d [_ [_ [r [t [Snap U]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have V:=RFJointImmValue.actual Snap ltac:(by rewrite U). rewrite U in V.
 have [px [sx AtX]]:=RFProduct.suffix _ _ _ _ _ Log (u::w::newer) (x::stalls++issue::tail) Logic.eq_refl.
 have [prior [before [sample [v [Older [EqX [st [env [VX X1]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ AtX.
 have Full:=RFLoadIssue.history _ _ _ _ Pulse _ _ _ _ _ v Older.
 unfold RFLoadIssue.held,RFLoadIssue.fresh in Full. rewrite -EqX in Full.
 have [pi [si AtI]]:=RFProduct.suffix _ _ _ _ _ Older stalls (issue::tail) Logic.eq_refl.
 have [pre [pr [i [iv [Tail [EqI [sti [ti [VI I]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ AtI.
 subst issue.
 have [f [p [packet [_ [Push Fields]]]]]:=Q.provenance _ _ _ pre Init _ _ _ _ iv (O.execution _ _ _ _ _ Tail) NZ.
 have [Tag Bytes]:=Mode _ _ _ _ _ _ _ Tail Push (Fields Instruction).
 have [prefix [input [suffix [initial [after [pv [_ [_ [_ [_ [_ At]]]]]]]]]]]:=Push.
 subst packet.
 have [K [Z M]]:=RFJointImmPacket.packet (RFStorage.snapshot pv) p Tag Bytes.
 have L:Store.acc 8488%num (lane_store iv)=RFJointImmValue.immediate (Store.acc 19145%num u).
 { rewrite Inst. change (Store.acc (CSRPortQueueRead.CSRPortQueueRead.output Immediate) (lane_store iv)=
    RFJointImmValue.immediate (CSRPortOpcode.CSRPortOpcode.instruction (Store.acc (CSRPortQueueRead.CSRPortQueueRead.output Instruction) (lane_store iv)))).
   rewrite !Fields. exact M. }
 rewrite Full L V. apply RFLoadOffset.T.fit_at_width.
 by rewrite /RFJointImmValue.immediate size_sext size_extract.
Qed.
Theorem derived old (Valid:RFJoint.proved old) choices init start xs final u w newer x older op :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (u::w::newer++x::older) ->
 RFJointCycle.all_before old (w::newer++x::older) ->
 normal op -> RFJointOperands.issued false u w newer x older -> RFJointImmOwner.source u older ->
 TLBAddressResident.effective x=C.fit (Fuint 39) (Store.acc (ReferenceLoads.address op) u).
Proof.
 move=> Init Log Earlier Normal Acc Off.
 have L:Store.acc 30773%num u=Store.acc 76117%num x:=
   RFJointOperands.operand _ Valid _ _ _ _ _ _ _ _ _ _ false false Init Log Earlier Acc.
 have [p [s [i [v [_ [_ [st [te [Snap U]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [px [sx AtX]]:=RFProduct.suffix _ _ _ _ _ Log (u::w::newer) (x::older) Logic.eq_refl.
 have [a [b [c [vx [_ [_ [r [t [VX X1]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ AtX.
 have Cut:=RFJointBus.value VX false false. cbn zeta in Cut. rewrite X1 in Cut.
 change (Store.acc 76117%num x=low 64 (Store.acc 8356%num x)) in Cut.
 have W:=path_value VX _ _ _ _ RFLoadIssue.left. rewrite X1 in W.
 have B:=read Snap op Normal. rewrite U in B.
 have D:=RFLoadOffset.actual Snap op. rewrite U in D.
 have I:=full_immediate _ _ _ _ _ _ _ _ _ _ Init Log Off.
 rewrite D /RFLoadOffset.requested /RFLoadOffset.A.effective MemoryDataRequest.MemoryDataRequest.fit39_over64.
 rewrite /TLBAddressResident.effective /RFLoadOffset.offset I B L Cut W.
 by rewrite !RFLoadOffset.T.fit_uint_low !(low_low _ (leqnn 64)).
Qed.
Theorem reference_satp {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2) :
 CSRPortStored.CSRPortStored.prior CSRPortPhysical.CSRPortPhysical.RSatp p1 (Some s0) s1 ->
 CSRPortData.CSRPortData.active (lane_store u) 11610%num=true ->
 R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 Store.acc 21029%num (lane_store u)=Store.acc 3603%num (lane_store v).
Proof.
 move=> Prior Live Eval.
 have A:=CSRPortPCWarm.CSRPortPCWarm.warm v w u Live.
 have B:=CSRPortStored.CSRPortStored.linked v w u CSRPortPhysical.CSRPortPhysical.RSatp Prior A Eval.
 have V:=CSRPortPhysical.CSRPortPhysical.current (ActualEdgeSnapshot.snap u) CSRPortPhysical.CSRPortPhysical.RSatp.
 exact (Logic.eq_trans V (Logic.eq_trans B (Logic.eq_sym (RFJointHitPins.satp (ActualEdgeSnapshot.snap v))))).
Qed.
Print Assumptions reference_satp.
Print Assumptions derived.
End TLBAddressOverlap.
From NutFixed Require Import TLBWalkLink TLBAddressPath TLBReadMuxGeneral TLBAddressFields TLBPairedQueue.
Module TLBAddressJoint.
Import TLBAddressResident TLBAddressOverlap.
Definition quiet z := is_zero (Store.acc 1297%num z) && (Store.acc 8367%num z == from_nat 3 1).
Definition stalled z := Store.acc 80196%num z == [::false].
Definition aligned (z:Store.t) p va := Store.acc 3603%num z=p /\ Store.acc 3621%num z=va.
Section History.
Variables (choices:F.invalid_choices) (initial:C.circuit_state).
Lemma adjacent x y past xs states :
 logged choices initial xs states (y::x::past) ->
 (quiet x -> Store.acc 3603%num y=Store.acc 3603%num x) /\
 (stalled x -> Store.acc 3621%num y=Store.acc 3621%num x) /\
 (Store.acc 80153%num x=zeros 3 -> is_zero (Store.acc 3726%num x)=false ->
  Store.acc 3621%num y=effective x).
Proof.
 move=> Log. have [p [s [i [w [L [Y _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [r [j [v [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ L.
 rewrite X Y. split.
 - move=> /andP[A /eqP B]. exact (satp_hold v w A B).
 split.
 - move=> /eqP B. exact (virtual_hold v w B).
 exact (capture v w).
Qed.
Lemma prior_root xs states v delay r past :
 logged choices initial xs states (v::delay++r::past) ->
 all quiet (r::delay) -> Store.acc 3603%num v=Store.acc 3603%num r.
Proof.
 revert xs states v. induction delay as [|a delay IH];move=> xs states v Log.
 - move=> /andP[Q _]. exact (proj1 (adjacent _ _ _ _ _ Log) Q).
 move=> /andP[R /andP[A Q]].
 have [p [s [i [w [L _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 exact (Logic.eq_trans (proj1 (adjacent _ _ _ _ _ Log) A)
   (IH p s a L (introT andP (conj R Q)))).
Qed.
Lemma virtual_load xs states r holds x past :
 logged choices initial xs states (r::holds++x::past) ->
 all stalled holds -> Store.acc 80153%num x=zeros 3 -> is_zero (Store.acc 3726%num x)=false ->
 Store.acc 3621%num r=effective x.
Proof.
 revert xs states r. induction holds as [|a holds IH];move=> xs states r Log.
 - move=> _. exact (proj2 (proj2 (adjacent _ _ _ _ _ Log))).
 move=> /andP[A Q] Idle Fire.
 have [p [s [i [w [L _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 exact (Logic.eq_trans (proj1 (proj2 (adjacent _ _ _ _ _ Log)) A)
   (IH p s a L Q Idle Fire)).
Qed.
End History.
Section Original.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Variables (init:C.sample) (initial:C.circuit_state) (xs:seq C.sample)
 (delay:seq Store.t) (r:Store.t) (holds:seq Store.t) (x:Store.t) (past:seq Store.t).
Local Notation ref:=(lane_store u).
Local Notation wait:=(lane_store w).
Local Notation terminal:=(lane_store v).
Local Notation newer:=(terminal::delay++r::holds).
Local Notation prior:=(wait::newer++x::past).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial.
Hypothesis Log:logged choices initial xs s2 (ref::prior).
Hypothesis Satp:CSRPortStored.CSRPortStored.prior CSRPortPhysical.CSRPortPhysical.RSatp p1 (Some s0) s1.
Hypothesis Live:CSRPortData.CSRPortData.active ref 11610%num=true.
Hypothesis Eval:R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2.
Hypothesis Stable:all quiet (r::delay).
Hypothesis Hold:all stalled holds.
Hypothesis Idle:Store.acc 80153%num x=zeros 3.
Hypothesis Fire:is_zero (Store.acc 3726%num x)=false.
Theorem packet old (Valid:RFJoint.proved old) op :
 RFJointCycle.all_before old prior ->
 RFJointLoadIssue.normal op ->
 RFJointOperands.issued false ref wait newer x past -> RFJointImmOwner.source ref past ->
 aligned r (Store.acc 21029%num ref) (C.fit (Fuint 39) (Store.acc (ReferenceLoads.address op) ref)).
Proof.
 move=> Earlier Normal Issued Source.
 have EA:=TLBAddressOverlap.derived _ Valid _ _ _ _ _ _ _ _ _ _ op Init Log Earlier Normal Issued Source.
 have P:=reference_satp v w u Satp Live Eval.
 have [ys [st AtV]]:=RFProduct.suffix _ _ _ _ _ Log [::ref;wait] (newer++x::past) Logic.eq_refl.
 change (logged choices initial ys st (terminal::(delay++r::holds)++x::past)) in AtV.
 rewrite -catA in AtV.
 have Root:=prior_root _ _ _ _ _ delay r _ AtV Stable.
 have [zs [q AtR]]:=RFProduct.suffix _ _ _ _ _ AtV (terminal::delay) (r::holds++x::past) Logic.eq_refl.
 have V:=virtual_load _ _ _ _ _ holds _ _ AtR Hold Idle Fire.
 exact (conj (Logic.eq_sym (Logic.eq_trans P Root)) (Logic.eq_trans V EA)).
Qed.
Theorem request old (Valid:RFJoint.proved old) op port y earlier :
 RFJointCycle.all_before old prior ->
 RFJointLoadIssue.normal op ->
 RFJointOperands.issued false ref wait newer x past -> RFJointImmOwner.source ref past ->
 TLBWalkLink.witness port ref prior=Some (y,earlier) ->
 TLBReadMuxGeneral.TLBReadMuxGeneral.selected y=true ->
 TLBAddressPath.bit y 4947%num=false ->
 TLBWalkLink.launch earlier=Some r ->
 TLBAddressPath.start r=true ->
 let p:=TLBAddressFields.ppn true (Store.acc 21029%num ref) in
 let i:=TLBAddressFields.vpn_index 2 (Store.acc (ReferenceLoads.address op) ref) in
 (Store.acc (TLBPairedQueue.addr_out port) ref=TLBAddressFields.ref_addr p i <->
  high 24 p=zeros 24).
Proof.
 move=> Earlier Normal Issued Source Dest Sel Walk Prev Begin p i.
 have [Root VA]:=packet old Valid op Earlier Normal Issued Source.
 have P:size p=44 by rewrite /p /TLBAddressFields.ppn size_extract.
 have I:size i=9 by rewrite /i /TLBAddressFields.vpn_index size_extract.
 have VPN:TLBAddressFields.vpn_index 2 (Store.acc 3621%num r)= i.
 { by rewrite VA /i -!(TLBAddressFields.displaced _ 2 (or_introl Logic.eq_refl))
      CheckerWiring.fitted_twice. }
 refine (iff_trans (TLBWalkLink.first_level _ _ _ _ _ _ _ Init Log port r y earlier p i
   Dest Sel Walk Prev Begin P I) _).
 rewrite Root VPN. split;first by move=> [[_ Hi] _].
 move=> Hi;exact (conj (conj Logic.eq_refl Hi) Logic.eq_refl).
Qed.
End Original.
Print Assumptions request.
End TLBAddressJoint.
