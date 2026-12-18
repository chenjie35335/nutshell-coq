From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows
 RFPortRun RFPortObservation RFPortJoint RFPortJointCycle RFPortJointWindow RFPortJointPC
 CSRPortPCSourcePrefix CSRPortPCSourceEndpoint.
Module RFJointIRQPC.
Import PCShort.

Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency
 CSRPortPCFuture.CSRPortPCFuture CSRPortPCSumWidth.CSRPortPCSumWidth
 CSRPortPCDestination.CSRPortPCDestination.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition needed (r:CSRPortPhysical.CSRPortPhysical.cell):=match r with
| CSRPortPhysical.CSRPortPhysical.RSepc | CSRPortPhysical.CSRPortPhysical.RMepc
| CSRPortPhysical.CSRPortPhysical.RMedeleg | CSRPortPhysical.CSRPortPhysical.RMtvec=>true
| _=>false end.
Definition prior x z phase s0 s1:=
 Store.acc 76658%num x=Store.acc 19164%num z /\
 CSRPortAnchors.CSRPortAnchors.prior phase s0 s1 /\
 forall r, needed r -> CSRPortStored.CSRPortStored.prior r phase (Some s0) s1.
Lemma prior_from_full x z phase s0 s1:
 PCShort.prior x z phase s0 s1 -> prior x z phase s0 s1.
Proof. move=> [M [A P]]. split;first exact M. split;first exact A. move=>r _. exact (P r). Qed.
Lemma pack x z past w phase s0 s1:
 (is_zero (Store.acc 19315%num z)=true -> low 16 (Store.acc 19145%num z)<>PCOriginMask.jr0) ->
 (canonical (CSRPortPCSequential.CSRPortPCSequential.advance z) <-> PCPlusBoundary.bound z) ->
 ((match CSRPortPCDestination.CSRPortPCDestination.route z with Offset|Call|Jump|Indirect=>True | _=>False end) ->
  (canonical (CSRPortPCJumpSources.CSRPortPCJumpSources.projected z) <-> PCJumpRange.selected z (w::x::past))) ->
 (~PCHalfHistory.affected past -> ~PCMarkerSource.affected past) ->
 (forall b,PCEpcHistory.safe b past <-> PCJumpRange.within (low 64 (CSRPortPCEpcTarget.CSRPortPCEpcTarget.epc x b))) ->
 CSRPortPCTrapReference.CSRPortPCTrapReference.reference z=PCVectorHistory.target z past ->
 (is_zero (Store.acc 19315%num z)=true -> PCInputRange.lifted x z (w::x::past)) ->
 PCReservedEX.selected x z=false ->prior x z phase s0 s1 ->limits x z past w -> PCFromEvents.remaining x z past phase s0 s1.
Proof.
 move=> Legal Range Targets CleanHalf Epc Vector Source AwayMode [Modes [Plain Full]]. rewrite /PCFromEvents.remaining /limits.
 case T:(is_zero (Store.acc 19315%num z)).
 - have Away: (low 16 (Store.acc 19145%num z)==PCOriginMask.jr0)=false
     by apply/eqP;exact (Legal T).
   have [Row [Stride [Taken _]]]:=Source T.
   unfold PCInputRange.selected in Taken.
   unfold normal. case Route:(CSRPortPCDestination.CSRPortPCDestination.route z) in Targets Taken |- *.
   + rewrite /sequential /PCFromEvents.normal /PCOriginMask.safe Away.
     move=> [Quiet Value]. split;last exact (proj2 Range (proj2 Stride Value)).
     move=> Four Branch. rewrite Row in Branch.
     split;last exact (CleanHalf (Quiet Four Branch)).
     exact (PCReservedEX.other _ _ AwayMode T Route Four).
   + move=> Q. exact (proj2 (Targets Logic.I) (proj2 Taken Q)).
   + move=> Q. exact (proj2 (Targets Logic.I) (proj2 Taken Q)).
   + move=> Q. exact (proj2 (Targets Logic.I) (proj2 Taken Q)).
   + move=> Q. exact (proj2 (Targets Logic.I) (proj2 Taken Q)).
   + move=> C0. split;first exact (Full CSRPortPhysical.CSRPortPhysical.RSepc Logic.eq_refl).
     exact (proj2 (PCJumpRange.exact_span _ (size_low 64 _)) (proj1 (Epc true) C0)).
   move=> C0. split;first exact (Full CSRPortPhysical.CSRPortPhysical.RMepc Logic.eq_refl).
   exact (proj2 (PCJumpRange.exact_span _ (size_low 64 _)) (proj1 (Epc false) C0)).
 unfold trapping. case:(CSRPortPCStride.CSRPortPCStride.four x).
 - move=> B. exact (PCJumpRange.collision _ _ (proj1 (PCVectorHistory.conflict _ _ _ Vector) B)).
 move=> Bound. split;first exact Modes. split;first by right;apply Full;reflexivity.
 split;last exact (PCJumpRange.trap _ (proj1 (PCVectorHistory.compatible _ _ Vector) Bound)). rewrite /CSRPortPCSources.saved.
 case:(is_zero (Store.acc 77999%num x));first exact (Full CSRPortPhysical.CSRPortPhysical.RMtvec Logic.eq_refl). exact Plain.
Qed.
Definition ledger (old:NutFixed.RFPortJoint.RFJoint.rule) choices inputs:=
 forall start prefix final rest past older i0 s0 i1 s1 i2
 (v:edge_view choices (F.Cycle (size prefix)) older i0 s0)
 (w:edge_view choices (F.Cycle (size (rcons prefix i0))) s0 i1 s1)
 (u:edge_view choices (F.Cycle (size (rcons (rcons prefix i0) i1))) s1 i2 final),
 let xs:=rcons (rcons (rcons prefix i0) i1) i2 in
 ProtocolRun.initial_run choices inputs start ->samples inputs=cat xs rest ->
 RFObservation.logged choices start prefix older past ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] older i0 false=Some s0 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size (rcons prefix i0))) 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size (rcons (rcons prefix i0) i1))) 1 [::lo_module_0] 0%num [::] s1 i2 false=Some final ->
 RFObservation.logged choices start xs final (lane_store u::lane_store w::lane_store v::past) ->
 RFJointCycle.all_before old (lane_store w::lane_store v::past) ->
 ordered (lane_store w::lane_store v::past) ->
 fires (lane_store w)=true ->later choices inputs start (lane_store u::lane_store w::lane_store v::past) ->
 forall small ret, generated_lo_run choices small=Some ret ->lo_assumptions_along choices small ->
 samples small=xs ->
 (forall base,ProtocolRun.initial_run choices small base <-> ProtocolRun.initial_run choices inputs base) ->
 ScopePCEntry.issued choices small ->ScopePCObservedFuture.source old choices small ->
 prior (lane_store v) (lane_store u) (F.Cycle (size (rcons prefix i0))) s0 s1.

Section Joint.
Variable old:NutFixed.RFPortJoint.RFJoint.rule.
Hypothesis Valid:NutFixed.RFPortJoint.RFJoint.proved old.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Front:ScopeIFUConflicts.avoided choices inputs.
Hypothesis Events:PCFromEvents.observed old choices inputs.
Hypothesis Ledger:ledger old choices inputs.
Hypothesis Routes:routes old choices inputs.
Theorem enough n:limited old choices inputs n.
Proof.
 induction n as [|n IH].
 - move=> start prefix final rest past prev i0 s0 i1 s1 i2 v w u recorded Init Split Pre EX Mid WB Log Earlier Order Fire Future. by [].
 move=> start prefix final rest past prev i0 s0 i1 s1 i2 v w u recorded Init Split Pre EX Mid WB Log Earlier Order Fire Future Bound.
 pose xs:=rcons (rcons (rcons prefix i0) i1) i2.
 have Positive:xs<>[::].
 { move=> Nil. have Bad:=f_equal (@size C.sample) Nil. by rewrite /xs size_rcons in Bad. }
 have [small [ret [SmallRun [SmallAlong [Eq First]]]]]:=
   PCStrictCut.prefix choices inputs result xs rest Run Along Split Positive.
 have Cut:samples inputs=cat (samples small) rest by rewrite Eq.
 have Le:size (samples small)<=n by rewrite Eq;exact Bound.
 have Short:=shrink _ _ _ _ _ _ Cut First Le IH.
 have SmallEvents:PCFromEvents.observed old choices small.
 { move=> base ys end0 tail history prior0 a state0 b state1 c e f g segment Begin Parts EarlierLog X M U Full Prior Ord Fire0 Future0.
   refine (Events base ys end0 (cat tail rest) history prior0 a state0 b state1 c e f g
      (proj1 (First base) Begin) _ EarlierLog X M U Full Prior Ord Fire0 (lift_later _ _ _ _ _ _ Cut Future0)).
   by rewrite Cut Parts -catA. }
 have SmallCases:=PCFromEvents.checked old Valid choices small ret SmallRun SmallEvents Short.
 have Traps:=CSRPortIFUFuture.CSRPortIFUActual.traps choices inputs Along.
 have Fragments:=ScopeIFUConflicts.derive choices inputs result Run Traps Front.
 have Issue:=restrict_issue _ _ _ _ Cut First
   (ScopeIFUSuccessor.issue choices inputs result Run Traps Fragments).
 have Resolved:=CSRPortPCSources.derive old (CSRPortPCIndirectLeft.CSRPortPCIndirectLeft.base old Valid)
    (CSRPortPCDecisionRead.aligns old Valid) choices small ret SmallRun SmallCases.
 have Source:=ScopePCObservedFuture.derive old choices small Issue
   (ScopePCFlowCases.derived old choices small ret SmallRun Issue Resolved).
 have Prior:=Ledger start prefix final rest past prev i0 s0 i1 s1 i2 v w u Init Split
   Pre EX Mid WB Log Earlier Order Fire Future small ret SmallRun SmallAlong Eq First Issue Source.
 have Clear:is_zero (Store.acc 19315%num (lane_store u))=true ->
    low 16 (Store.acc 19145%num (lane_store u))<>PCOriginMask.jr0.
 { move=> No.
   have Live:=CSRPortPCRegular.CSRPortPCRegular.active _ _ _ _ _ _ _ Log Fire.
   have Off:CSRPortData.CSRPortData.active (lane_store u) 19315%num=false
     by rewrite /CSRPortData.CSRPortData.active No.
   have [_ [Fetch _]]:=CSRPortCommandCommit.CSRPortCommandCommit.quiet (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u) Off.
   have Ref:=CSRPortCommandCommit.CSRPortCommandCommit.actual v w u (negbT Live) Fetch.
   have EarlierLog:=RFObservation.append _ _ _ _ _ _ _ _ Pre EX (view_root v).
   have EarlierCut:samples inputs=cat (rcons prefix i0) (i1::i2::rest)
     by rewrite Split /recorded !cat_rcons.
   have Legal:=PCNoJR.selected _ _ _ _ _ _ _ _ Init Along EarlierCut EarlierLog
      (proj1 (CSRPortPCObserved.CSRPortPCObserved.entry v w u Fire)).
   rewrite Ref /CSRPortOpcode.CSRPortOpcode.instruction
     ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
     -(@low_as_extract 32 _ (Logic.eq_refl true)) !(low_low _ (Logic.eq_refl true:16<=32)).
   exact Legal. }
 have Live:=CSRPortPCRegular.CSRPortPCRegular.active _ _ _ _ _ _ _ Log Fire.
 have Span:=PCPlusBoundary.observed v w u _ _ _ Log Order Live.
 have SourceFields:=PCInputRange.actual v w u _ _ _ Log Order Live.
 have Class:is_zero (Store.acc 19315%num (lane_store u))=true ->
    PCInputJump.path (PCReservedEX.encoded (lane_store v))
      (lane_store w::lane_store v::past)=CSRPortPCDestination.CSRPortPCDestination.route (lane_store u).
 { move=> NoTrap.
   have Off:CSRPortData.CSRPortData.active (lane_store u) 19315%num=false
     by rewrite /CSRPortData.CSRPortData.active NoTrap.
   have [_ [Fetch Legal]]:=CSRPortCommandCommit.CSRPortCommandCommit.quiet (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u) Off.
   have Ref:Store.acc 19145%num (lane_store u)=PCReservedEX.encoded (lane_store v):=
     CSRPortCommandCommit.CSRPortCommandCommit.actual v w u (negbT Live) Fetch.
   have Trace:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.run _ _ _ _ _ Pre.
   have Parts:samples inputs=cat prefix (i0::i1::i2::rest) by rewrite Split /recorded !cat_rcons.
   have Actual:=CSRPortAlignHistory.CSRPortAlignHistory.actual choices inputs result Run
     start prefix i0 i1 i2 rest prev s0 s1 final v.
   rewrite -(size_rcons prefix i0) -(size_rcons (rcons prefix i0) i1) in Actual.
   have PC:=PCFromEvents.even choices inputs result Run start prefix final rest past prev i0 s0 i1 s1 i2 v w u
      Init Split Pre EX Mid WB Log Order (negbT Live).
   have Aligned:=Actual w u Init Parts Trace EX Mid WB (PCFallThrough.matched u (negbT Live) PC).
   rewrite -Ref. exact (PCInputJump.routed u _ (PCInputBranch.read old Valid _ _ _ _ _ _ _ Init Log Earlier) Live Aligned Legal). }
 have RawLimits:=Routes start prefix final rest past prev i0 s0 i1 s1 i2 v w u
   Init Split Pre EX Mid WB Log Earlier Order Fire Future.
 have Window:=Events start prefix final rest past prev i0 s0 i1 s1 i2 v w u
   Init Split Pre EX Mid WB Log Earlier Order Fire Future.
 have [Quiet Slot]:=PCInputTrap.resolve v w u past EX WB Live Window (proj1 Prior)
   (proj2 (proj2 Prior) CSRPortPhysical.CSRPortPhysical.RMedeleg Logic.eq_refl).
 have Limits:=route_word _ _ _ _ _ _ Quiet Slot Class RawLimits.
 case Chosen:(PCReservedEX.selected (lane_store v) (lane_store u)) in Limits.
 - left.
   have Old:=RFObservation.append _ _ _ _ _ _ _ _ Pre EX (view_root v).
   have No:is_zero (Store.acc 19315%num (lane_store u))=true.
   { rewrite /PCReservedEX.selected in Chosen.
     by case E:(is_zero (Store.acc 19315%num (lane_store u))) in Chosen |- *. }
   have [_ [_ [_ Selected]]]:=SourceFields No.
   exact (PCReservedEX.permit v w u _ _ _ Init Old Window Live Chosen Span
      (proj2 (Selected choices (F.Cycle (size prefix))) Limits)).
 right.
 have OldRS1:=PCJumpRange.old_read _ Valid _ _ _ _ _ _ _ Init Log Earlier.
 exact (pack _ _ _ _ _ _ _ Clear Span
   (PCJumpRange.address (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u) _ OldRS1)
   (PCHalfHistory.reduce _ _ _ _ _ _ _ _ _ _ _ Run Init Split Log)
   (PCEpcHistory.surviving _ _ _ prefix _ _ _ _ v Init Pre)
   (PCVectorHistory.address v w u _ _ _ _ Init Pre WB (negbT Live)
     (proj1 (proj2 Prior)) (proj2 (proj2 Prior) CSRPortPhysical.CSRPortPhysical.RMtvec Logic.eq_refl))
   SourceFields Chosen Prior Limits).
Qed.
Theorem derive:PCFromEvents.local_cases old choices inputs.
Proof.
 move=> start prefix final rest past prev i0 s0 i1 s1 i2 v w u recorded Init Split Pre EX Mid WB Log Earlier Order Fire Future.
 exact (enough (size (samples inputs)) start prefix final rest past prev i0 s0 i1 s1 i2 v w u
  Init Split Pre EX Mid WB Log Earlier Order Fire Future (smaller _ _ _ _ _ _ Log Future)).
Qed.
End Joint.
End RFJointIRQPC.

Definition irq_pc_audit := (@RFJointIRQPC.prior_from_full,@RFJointIRQPC.pack,@RFJointIRQPC.enough,@RFJointIRQPC.derive).
Print Assumptions irq_pc_audit.
