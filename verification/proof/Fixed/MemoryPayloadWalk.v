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
Module MemoryPayloadWalk.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFObservation
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone MemoryPayloadWalkStep RFJointBusyOrigin.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition address s:=C.fit (Fuint 64) (LoFirrtl.addB_ext (Store.acc 8356%num s) (RFLoadIssue.held s)).
Lemma ex {choices ph prev i states} (v:edge_view choices ph prev i states):
 TLBAddressResident.effective (lane_store v)=C.fit (Fuint 39) (address (lane_store v)).
Proof.
 unfold address,TLBAddressResident.effective,RFLoadIssue.held,lane_store.
 by rewrite MemoryDataRequest.MemoryDataRequest.fit39_over64 (CheckerWiring.path_value (RFStorage.snapshot v) _ _ _ _ RFLoadIssue.left).
Qed.
Lemma kept {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (u:edge_view choices p1 s0 i1 s1):
 Store.acc 8924%num (lane_store v)=[::false] -> address (lane_store u)=address (lane_store v).
Proof.
 move=> Q. have Quiet:is_zero (Store.acc 8924%num (lane_store v))=true by rewrite Q.
 have Left:Store.acc 8356%num (lane_store u)=Store.acc 8356%num (lane_store v):=
   (proj1 (CSRPortIssueCapture.CSRPortIssueCapture.locked v u)) Quiet CSRPortIssueRegisters.CSRPortIssueRegisters.Left.
 have Offset:=RFLoadIssue.step v u. rewrite Quiet in Offset.
 by rewrite /address Left Offset.
Qed.
Definition ongoing z:=Store.acc 80458%num z != zeros 2.
Definition pair z:=(Store.acc 3603%num z,address z).
Lemma lower (b:bool) z: size (TLBAddressFields.vpn_index (if b then 1 else 0) z)=9.
Proof. by case:b;rewrite /TLBAddressFields.vpn_index size_extract. Qed.
Lemma lower_case (b:bool) : let n:=if b then 1 else 0 in n = 2 \/ n = 1 \/ n = 0.
Proof. case:b=> /=;[right;left;reflexivity|right;right;reflexivity]. Qed.
Section History.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (start:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Clear:RFJointBusyHistory.no_abort choices inputs start.
Import LoRunPrefixSamples.LoRunPrefixSamples.
Lemma translated : forall xs prev, ProtocolRun.execute choices start xs prev ->
 forall rest,samples inputs=xs++rest ->
 forall phase j states (w:edge_view choices phase prev j states),
 visible(lane_store w) -> Store.acc 3621%num (lane_store w)=C.fit (Fuint 39)(address(lane_store w)).
Proof.
 elim/last_ind=>[|xs i IH] prev Trace rest Split ph j states w Active.
 - change (Some start=Some prev) in Trace. injection Trace as Eq. subst prev.
   have [one [R1 [_ T]]]:=RFJointPageToken.initialized choices _ start Init.
   have Tok:=proj1 Active. rewrite (RFJointPageToken.current_carry w _ R1) T in Tok. discriminate Tok.
 have [before [Exec Eval]]:=ProtocolRun.split_last choices start xs i prev Trace.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 have Full:samples inputs=xs++i::rest by rewrite Split -cats1 -catA.
 have Pend:pending (lane_store w).
 { unfold pending. rewrite (RFJointTokenHistory.translating choices _ start Init _ _ _ _ _ w Trace (proj1 Active) (proj2 Active)). discriminate. }
 have [Hold _]:=RFJointBusyHistory.held choices inputs start Init Along Clear xs rest _ _ _ v _ _ _ w Full Exec Eval Pend.
 rewrite (kept v w Hold).
 case Fire:(is_zero (Store.acc 3726%num (lane_store v))).
 - have [Zero Prev]:=MemoryPayloadWalkStep.previous choices _ start xs _ _ _ _ v _ _ _ w Init Exec Active Fire.
   exact (Logic.eq_trans (RFJointHitPins.kept3621 v w Zero) (IH _ Exec _ Full _ _ _ v Prev)).
 have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed choices inputs start xs (i::rest) _ _ _ v Init Along Full Exec.
 exact (Logic.eq_trans (TLBAddressResident.capture v w Idle Fire) (ex v)).
Qed.
Lemma one xs final x y past rest :
 logged choices start xs final (y::x::past) -> samples inputs=xs++rest ->
 ongoing y -> ongoing x ->
 pair y=pair x /\ (visible x ->Store.acc 3621%num x=C.fit (Fuint 39) (address x)).
Proof.
 move=> Log Split /eqP Next /eqP Current.
 have [p [s1 [i [w [Tail [Y [E _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [v [Old [X [D Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 subst xs p x y.
 have Full:samples inputs=q++j::i::rest by rewrite Split -!cats1 -!catA.
 have Exec:=MemoryWidthHistory.execute _ _ _ _ _ Old.
 split;last exact (translated _ _ Exec _ Full _ _ _ v).
 have [Hold _]:=RFJointBusyHistory.held choices inputs start Init Along Clear q (i::rest) _ _ _ v _ _ _ w Full Exec Eval Next.
 have [_ Unit]:=RFJointBusyHistory.seen choices inputs start Init Along Clear q (j::i::rest) _ _ _ _ v Full Exec Current.
 rewrite (LSUResponseRegister.LSUResponseRegister.current_carry w _ (view_root v)) in Next.
 have [Reset _]:=RFJointBusyOrigin.origin choices _ start q _ _ _ _ v Init Exec Next.
 by rewrite /pair (TLBAddressResident.satp_hold v w Reset Unit) (kept v w Hold).
Qed.
Lemma carry delay r past :
 forall terminal xs final rest,logged choices start xs final (terminal::delay++r::past) ->
 samples inputs=xs++rest -> all ongoing (terminal::delay++[::r]) -> visible r ->
 pair terminal=pair r /\ Store.acc 3621%num r=C.fit (Fuint 39) (address r).
Proof.
 elim:delay=>[|a delay IH] z xs final rest Log Split /andP[Z Rest] Active.
 - have /andP[R _]:=Rest. have [Pair V]:=one _ _ _ _ _ _ Log Split Z R.
   exact (conj Pair (V Active)).
 have /andP[A _]:=Rest. have [Pair _]:=one _ _ _ _ _ _ Log Split Z A.
 have [p [s1 [i [w [Tail [_ [E _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Full:samples inputs=p++i::rest by rewrite Split E -cats1 -catA.
 have [T V]:=IH _ _ _ _ Tail Full Rest Active. exact (conj (Logic.eq_trans Pair T) V).
Qed.
Section Original.
Context {p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Variables (xs rest:seq C.sample) (delay:seq Store.t) (r:Store.t) (past:seq Store.t).
Local Notation ref:=(lane_store u).
Local Notation wait:=(lane_store w).
Local Notation terminal:=(lane_store v).
Local Notation prior:=(wait::terminal::delay++r::past).
Hypothesis Log:logged choices start xs s2 (ref::prior).
Hypothesis Split:samples inputs=xs++rest.
Hypothesis Active:visible r.
Hypothesis Stayed:all ongoing (terminal::delay++[::r]).
Hypothesis Satp:CSRPortStored.CSRPortStored.prior CSRPortPhysical.CSRPortPhysical.RSatp p1 (Some s0) s1.
Hypothesis Live:CSRPortData.CSRPortData.active ref 11610%num=true.
Hypothesis Eval:R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2.
Lemma selected :
 Store.acc 3603%num terminal=Store.acc 3603%num r /\
 Store.acc 3621%num r=C.fit (Fuint 39) (address terminal).
Proof.
 have [p [s [i [a [Tail [_ [E _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [t [j [b [Old [_ [D _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have Full:samples inputs=q++j::i::rest by rewrite Split E D -!cats1 -!catA.
 have [Same VA]:=carry delay r past _ _ _ _ Old Full Stayed Active.
 unfold pair in Same. injection Same as Root W. split;first exact Root. by rewrite W.
Qed.
Lemma vpn n: n = 2 \/ n = 1 \/ n = 0 ->
 TLBAddressFields.vpn_index n (Store.acc 3621%num r)=TLBAddressFields.vpn_index n (address terminal).
Proof.
 move=> K. by rewrite (proj2 selected) -!(TLBAddressFields.displaced _ n K) CheckerWiring.fitted_twice.
Qed.
Theorem request port y earlier :
 TLBWalkLink.witness port ref prior=Some (y,earlier) ->
 TLBReadMuxGeneral.TLBReadMuxGeneral.selected y=true ->
 TLBAddressPath.bit y 4947%num=false ->
 TLBWalkLink.launch earlier=Some r ->
 TLBAddressPath.start r=true ->
 let p:=TLBAddressFields.ppn true (Store.acc 21029%num ref) in
 let i:=TLBAddressFields.vpn_index 2 (address terminal) in
 (Store.acc (TLBPairedQueue.addr_out port) ref=TLBAddressFields.ref_addr p i <->
  high 24 p=zeros 24).
Proof.
 move=> Dest Sel Walk Prev Begin p i.
 have Root:=Logic.eq_sym (Logic.eq_trans (TLBAddressOverlap.reference_satp v w u Satp Live Eval) (proj1 selected)).
 have P:size p=44 by rewrite /p /TLBAddressFields.ppn size_extract.
 have I:size i=9 by rewrite /i /TLBAddressFields.vpn_index size_extract.
 have VPN:=vpn 2 (or_introl Logic.eq_refl).
 refine (iff_trans (TLBWalkLink.first_level _ _ _ _ _ _ _ Init Log port r y earlier p i
   Dest Sel Walk Prev Begin P I) _).
 rewrite Root VPN. split;first by move=> [[_ Hi] _].
 move=> Hi;exact (conj (conj Logic.eq_refl Hi) Logic.eq_refl).
Qed.
Theorem child parent port prior_r y earlier :
 TLBWalkLink.witness parent ref prior=Some (r,prior_r) ->
 TLBReadMuxGeneral.TLBReadMuxGeneral.selected r=true ->
 TLBWalkLink.witness port ref prior=Some (y,earlier) ->
 TLBReadMuxGeneral.TLBReadMuxGeneral.selected y=true ->
 TLBAddressPath.bit y 4947%num=false ->
 TLBWalkLink.launch earlier=Some r -> TLBAddressPath.start r=false ->
 let n:=if TLBAddressPath.bit r 5171%num then 1 else 0 in
 let i:=TLBAddressFields.vpn_index n (address terminal) in
 (Store.acc (TLBPairedQueue.addr_out port) ref=TLBAddressFields.ref_addr (TLBWalkLink.page parent ref) i <->
  high 24 (TLBWalkLink.page parent ref)=zeros 24).
Proof.
 move=> Src Sel Dest Read Walk Prev Adv n i.
 have I:size i=9:=lower (TLBAddressPath.bit r 5171%num) (address terminal).
 have K:=lower_case (TLBAddressPath.bit r 5171%num).
 refine (iff_trans (TLBWalkLink.linked _ _ _ _ _ _ _ Init Log parent port r prior_r y earlier i
   Src Sel Dest Read Walk Prev Adv I) _).
 split;first by move=> [Hi _]. move=> Hi;exact (conj Hi (vpn n K)).
Qed.
End Original.
End History.
Definition audit:=(@request,@child).
Print Assumptions audit.
End MemoryPayloadWalk.
