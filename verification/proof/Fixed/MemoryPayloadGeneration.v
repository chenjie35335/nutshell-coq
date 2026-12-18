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
Module MemoryPayloadGeneration.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFObservation
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone MemoryPayloadWalkStep
 MemoryPayloadWalk LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
(* Stop at the most recent overwriting issue or reset. The issuing cycle
   still carries its predecessor's EX operands and is excluded. *)
Definition retained z:=is_zero (Store.acc 8924%num z) && is_zero (Store.acc 1297%num z).
Fixpoint segment (past:seq Store.t) :=
 if past is z::tail then if retained z then z::segment tail else [::] else [::].
Lemma include_left (x:Store.t) (xs ys:seq Store.t):List.In x xs -> List.In x (xs++ys).
Proof. elim:xs=> [|z xs IH];first by []. move=> [E|In];first by left. right. exact (IH In). Qed.
Lemma segment_tail past:exists rest,past=segment past++rest.
Proof.
 elim:past=>[|z tail [rest E]];first by exists [::].
 cbn [segment]. case:(retained z);last by exists (z::tail).
 exists rest. exact (f_equal (cons z) E).
Qed.
Definition lsu z:=Store.acc 8367%num z=from_nat 3 1.
Lemma held {choices p q prev i j s0 s1}
 (v:edge_view choices p prev i s0) (w:edge_view choices q s0 j s1):
 retained (lane_store v) ->lsu (lane_store w) ->
 lsu (lane_store v) /\ pair (lane_store w)=pair (lane_store v).
Proof.
 move=> /andP[Q Warm] Unit.
 have Lock:=proj1 (CSRPortIssueCapture.CSRPortIssueCapture.locked v w) Q.
 have Old:lsu (lane_store v):=Logic.eq_trans
   (Logic.eq_sym (Lock CSRPortIssueRegisters.CSRPortIssueRegisters.Unit)) Unit.
 have Left:Store.acc 8356%num (lane_store w)=Store.acc 8356%num (lane_store v):=
   Lock CSRPortIssueRegisters.CSRPortIssueRegisters.Left.
 have Offset:=RFLoadIssue.step v w. rewrite Q in Offset.
 split;first exact Old.
 by rewrite /pair /address (TLBAddressResident.satp_hold v w Warm Old) Left Offset.
Qed.
Lemma historical choices start xs final terminal past r:
 logged choices start xs final (terminal::past) -> lsu terminal ->
 List.In r (segment past) -> pair terminal=pair r.
Proof.
 revert xs final terminal. induction past as [|x past IH];move=> xs final terminal Log Unit Member.
 - contradiction.
 cbn [segment] in Member. case Keep:(retained x) in Member;last contradiction.
 have [p [s1 [i [w [Tail [Y _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [v [_ [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 subst x terminal. have [Prev Same]:=held v w Keep Unit.
 case:Member=>[E|Member];first by rewrite -E;exact Same.
 exact (Logic.eq_trans Same (IH _ _ _ Tail Prev Member)).
Qed.
Lemma suffix l past y earlier:
 TLBWalkLink.written l past=Some(y,earlier) ->
 (forall tail,TLBWalkLink.written l (past++tail)=Some(y,earlier++tail)) /\
 (forall r,List.In r earlier -> List.In r past).
Proof.
 elim:past=>[|x past IH];first discriminate.
 cbn [TLBWalkLink.written cat]. case:(TLBPairedQueue.accepted l x).
 - move=> [<- <-]. split;first by move=> tail.
   by move=> r In;right.
 move=> W. have [Write In]:=IH W.
 split;first exact Write. by move=> r Member;right;apply In.
Qed.
Lemma seen l x past y earlier:
 TLBWalkLink.witness l x past=Some(y,earlier) ->
 (forall tail,TLBWalkLink.witness l x (past++tail)=Some(y,earlier++tail)) /\
 (forall r,List.In r earlier -> List.In r past).
Proof.
 unfold TLBWalkLink.witness. case:(TLBPairedQueue.empty l x);last exact (suffix _ _ _ _).
 move=> [<- <-]. by split.
Qed.
Lemma owner earlier r:TLBWalkLink.launch earlier=Some r ->
 List.In r earlier /\ (TLBAddressPath.start r || TLBAddressPath.advance r) /\
 forall tail,TLBWalkLink.launch (earlier++tail)=Some r.
Proof.
 elim:earlier=>[|x past IH];first discriminate.
 cbn [TLBWalkLink.launch cat]. case E:(TLBAddressPath.start x || TLBAddressPath.advance x).
 - move=> [<-]. split;first by left. by split.
 move=> Update. have [In Rest]:=IH Update.
 split;first by right. exact Rest.
Qed.
Section Actual.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (initial:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Clear:RFJointBusyHistory.no_abort choices inputs initial.
Lemma virtual xs final stores:
 logged choices initial xs final stores -> forall rest,samples inputs=xs++rest ->
 forall r,List.In r stores -> visible r ->
 Store.acc 3621%num r=C.fit (Fuint 39) (address r).
Proof.
 move=> Log. induction Log as [|p prev tail i states st Log IH Eval Root].
 - move=> rest Split r In. contradiction.
 move=> rest Split r In Active.
 have Full:samples inputs=p++i::rest by rewrite Split -cats1 -catA.
 case:In=>[E|In];last exact (IH _ Full _ In Active).
 subst r. have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. injection Root as Same. subst st.
 exact (translated choices inputs initial Init Along Clear p prev
    (MemoryWidthHistory.execute _ _ _ _ _ Log) _ Full _ _ _ v Active).
Qed.
Lemma after xs final wait terminal past rest:
 logged choices initial xs final (wait::terminal::past) ->samples inputs=xs++rest ->
 lsu terminal ->visible wait -> pair wait=pair terminal.
Proof.
 move=> Log Split Unit Active.
 have [p [s1 [i [w [Tail [Y [E _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [v [Old [X [D Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 subst xs p wait terminal.
 have Full:samples inputs=q++j::i::rest by rewrite Split -!cats1 -!catA.
 have Exec:=MemoryWidthHistory.execute _ _ _ _ _ Old.
 have Next:RFJointBusyOrigin.pending (lane_store w).
 { unfold RFJointBusyOrigin.pending.
   rewrite (RFJointTokenHistory.translating choices _ initial Init _ _ _ _ _ w
       (MemoryWidthHistory.execute _ _ _ _ _ Tail) (proj1 Active) (proj2 Active)). discriminate. }
 have [Hold _]:=RFJointBusyHistory.held choices inputs initial Init Along Clear q (i::rest)
       _ _ _ v _ _ _ w Full Exec Eval Next.
 unfold RFJointBusyOrigin.pending in Next.
 rewrite (LSUResponseRegister.LSUResponseRegister.current_carry w _ (view_root v)) in Next.
 have [Reset _]:=RFJointBusyOrigin.origin choices _ initial q _ _ _ _ v Init Exec Next.
 by rewrite /pair (TLBAddressResident.satp_hold v w Reset Unit) (kept v w Hold).
Qed.
Theorem source xs final rest ref wait terminal past l y earlier r :
 logged choices initial xs final (ref::wait::terminal::past) ->
 samples inputs=xs++rest -> lsu terminal ->
 (forall z,List.In z (ref::wait::terminal::past) ->
   TLBAddressPath.start z || TLBAddressPath.advance z -> visible z) ->
 TLBWalkLink.witness l ref (wait::terminal::segment past)=Some(y,earlier) ->
 TLBWalkLink.launch earlier=Some r ->
 exists previous, TLBWalkLink.witness l ref (wait::terminal::past)=Some(y,previous) /\
   TLBWalkLink.launch previous=Some r /\ Store.acc 3603%num terminal=Store.acc 3603%num r /\
   Store.acc 3621%num r=C.fit (Fuint 39) (address terminal).
Proof.
 move=> Log Split Unit All Hit Launch.
 have [Write Sub]:=seen _ _ _ _ _ Hit.
 have [In [Active Extend]]:=owner _ _ Launch.
 have Found:=Sub _ In.
 have [tail E]:=segment_tail past.
 have Recorded:List.In r (ref::wait::terminal::past).
 { right. rewrite {1}E. change (List.In r ((wait::terminal::segment past)++tail)).
   apply include_left.
   exact Found. }
 have Act:=All _ Recorded Active.
 have VA:=virtual _ _ _ Log _ Split _ Recorded Act.
 have [p [s1 [i [w [Tail [_ [D _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [v [Old _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have Full:samples inputs=p++i::rest by rewrite Split D -cats1 -catA.
 have Same:pair terminal=pair r.
 { case:Found=> [Ew|[Et|Member]].
   - subst r. exact (Logic.eq_sym (after _ _ _ _ _ _ Tail Full Unit Act)).
   - by rewrite -Et.
   exact (historical _ _ _ _ _ _ _ Old Unit Member). }
 exists (earlier++tail). split.
 - rewrite {1}E. exact (Write tail).
 split;first exact (Extend tail).
 unfold pair in Same. injection Same as A B. split;first exact A. by rewrite B.
Qed.
End Actual.
Print Assumptions source.
End MemoryPayloadGeneration.
