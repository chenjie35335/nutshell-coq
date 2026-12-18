From Coq Require Import Arith.Wf_nat.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 ActualEdgeSnapshot CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRPortEntryRegister CSRPortResetWarm CSRPortResetFacts.
From NutFixed Require Import CSRPortModeTime CSRPortModeDriver CSRPortModeLogic CSRPortModeRegisters.
From NutFixed Require Import CSRPortModeHistory.

From NutFixed Require Import RFPortJointGuardTraps RFPortJointMedeleg RFPortJointIRQOrigin
 CSRPortEventRequests CSRPortCommandWindow CSRPortCommandAlignment CSRPortModeRetire
 CSRPortModeConditions CSRPortReturnBoundary CSRPortPlainWalk CSRPortPlainOther
 CSRPortLegalBits CSRPortPhysical RFPortJoint RFPortJointCycle.
From NutFixed Require Import RFPortJointMode RFPortJointGuardVisible RFPortJointGuardSwitch
 RFPortJointThree CSRPortTrapPulse CSRPortUnitRetire CSRPortReturnActive CSRPortEventOwnership
 CSRPortPlainIdle CSRPortNoForeign CSRPortPlainWalk CSRPortLog CSRPortSyncControl CSRPortOpcode
 CSRPortGuardPolicy CSRPortGuardIntent CSRPortGuardRoute CSRPortSyncCells CSRPortReserved
 RFPortJointIRQStep CSRPortWritePolicy PCPortRegisters CSRPortUniform CSRPortTransactionSlim CSRPortPlainAccess CSRPortSyncEvents CSRPortFaultCommitted CSRPortGroupWalk CSRPortGroupClose
 CSRPortGuardShapeHistory CSRPortGuardShape CSRPortDelegationShape CSRPortSoftware CSRPortOldBank
 CSRPortPhysicalEvidence CSRPortUniform FixedCSRReadResult CSRPortPCResolvedViews
 CSRPortEventCold CSRPortEventSignal CSRPortTrapHistory CSRPortResetLift CSRPortResetRun.
From NutFixed Require LatestBoolSources LatestVisibleWrite.
From NutFixed Require Import RFPortJointGuardMode RFPortJointPC RFPortJointIRQVisible RFPortJointIRQDispatch.
From NutFixed Require Import EventReplayDemand EventReplayClients EventReplayConsumed CSRPortDecode CSRPortPlainMatch CSRPortRS1Prior RFPortObservation RFPortRun.
From NutFixed Require Import RFPortJointLastRead RFPortJointWindow RFPortJointOperands RFPortJointActive
 RFPortJointBus RFPortJointIRQOrigin CSRPortReadSources CSRPortTransactionSlim CSRPortWritePolicy
 CSRPortOpcode CSRPortPlainEnable CSRPortIssueEnable CSRPortALU CSRPortIRQRoute
 CSRPortThreeView CSRPortPermission CSRPortPlainFrame CSRPortSelectors CSRPortGuardMasks
 CSRPortGuardRoute CSRPortArithmetic CSRPortTrapLogic CSRPortStatusPolicy FixedCSRXLen.
Module RFJointGuardRead.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortOpcode.CSRPortOpcode.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Local Notation hit:=CSRPortWritePolicy.CSRPortWritePolicy.hit.
Local Notation fetch:=CSRPortTransactionSlim.CSRPortTransactionSlim.fetched.
Local Notation denied:=CSRPortLegalBits.CSRPortLegalBits.denied.
Local Notation packet:=CSRPortTransactionSlim.CSRPortTransactionSlim.packet.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
(* This is only an activity predicate for the group prefix iterator.
   It asserts no register value.  All data come from the selected RS1. *)
Definition active_only:RFJoint.rule:=fun _ u _ _=>RFJointActive.valid u.
Lemma marker choices inputs:windows choices inputs (fun start path _ _ final _ _=>
 RFJointIRQClosure.before choices active_only start path final).
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB a older Log.
 have [p [s [z [view [Old _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 move=> e In. clear Log view. induction Old as [|prefix pr earlier h cur st Prior IH Eval Root];first exact Logic.I.
 split;first exact IH. move=> _ _.
 apply (RFJointActive.step active_only e _ _ _ _ _ _ _ Init (RFObservation.append _ _ _ _ _ _ _ _ Prior Eval Root)).
 destruct earlier as [|w' [|x' past]];try exact Logic.I.
 move=> Live _ _ _. right. exact Live.
Qed.
Definition selected y:=hit y 770=true \/ exists b,hit y (RFJointGuardSwitch.address b)=true.
Definition selected_read f y w x past:=match f with
 |RW|RS|RC=>RFJointLastRead.requested y (w::x::past)
 |_=>True end.
Definition required choices inputs:=forall start xs final rest y w x past f,
 ProtocolRun.initial_run choices inputs start ->samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::w::x::past) ->
 fetch f y -> denied y=false ->selected y ->selected_read f y w x past.
Lemma pfx choices inputs small rest:
 samples inputs=cat (samples small) rest ->
 (forall base,ProtocolRun.initial_run choices small base <-> ProtocolRun.initial_run choices inputs base) ->
 required choices inputs ->required choices small.
Proof.
 move=> Cut First Old start xs final tail y w x past f Init At.
 refine (Old _ _ _ (cat tail rest) y w x past f (proj1 (First start) Init) _).
 by rewrite Cut At -catA.
Qed.
Lemma source choices init start xs final y w x past f:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (y::w::x::past) ->
 selected_read f y w x past ->
 @RFJointIRQStep.source_window y w x past f -> CSRPortReadSources.CSRPortReadSources.gpr f x y.
Proof.
 move=> Init Log Earlier.
 have Bank:RFJointLastRead.requested y (w::x::past) ->
   RFPortJointOperands.RFJointOperands.issued false y w [::] x past ->
   Store.acc 76039%num x=Store.acc 30773%num y.
 { move=> Request Issue.
   have Ref:=RFJointLastRead.operand _ _ _ _ _ _ _ _ _ Init Log Request Issue.
   have [p [st [a [u [Before _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
   have [q [t [j [m [Prior _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
   have [z [r [k [v [_ [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Prior.
   have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
   have [_ [Left _]]:=CSRPortThreeView.CSRPortThreeView.ports Snap.
   have Cut:=RFPortJointBus.RFJointBus.value Snap false false.
   change (Store.acc 76039%num (lane_store v)=CSRPortThreeView.CSRPortThreeView.src (Store.acc 8356%num (lane_store v))) in Left.
   change (Store.acc 76117%num (lane_store v)=low 64 (Store.acc 8356%num (lane_store v))) in Cut.
   change (Store.acc 30773%num y=Store.acc 76117%num x) in Ref.
   rewrite Ref X Cut Left /CSRPortThreeView.CSRPortThreeView.src fit_uint_low -(@low_as_extract 64 _ Logic.eq_refl).
   by rewrite low_low. }


 destruct f;try exact (fun _=>Logic.I);exact (Bank Earlier).
Qed.
End RFJointGuardRead.
From NutFixed Require Import RFPortReference RFPortTypes RFPortEffect RFPortAssertions
 RFPortIMC CheckerRoutes CheckerRowsExact RFPortProduct.
Module RFJointReadWitness.
Import ReferenceLayout ReferenceTypes RFObservation ActualFlatEdgeView ActualRegisterLane
 CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortOpcode.CSRPortOpcode.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Definition checked e choices inputs result:=
 property (target (path e)) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result).
Lemma single choices inputs result start u w past e:
 generated_lo_run choices inputs=Some result -> ProtocolRun.initial_run choices inputs start ->
 logged choices start (samples inputs) (C.final_state result) (u::w::past) ->
 List.In e lanes -> RFJointActive.valid u -> checked e choices inputs result ->
 RFJointLastRead.agrees e u w past.
Proof.
 move=> Run Init Log Member Live Rows.
 have Compare:=Rows.
 have [state [Root On]]:=RFJointGuardEarlier.current _ _ _ _ _ _ _ _ Run Log Member Live.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst state.
 have [observed [entries [Recorded [[base [Old D]] Values]]]]:=generated_observation _ _ _ Run.
 rewrite (S.root Snap) in Recorded. have SameSt:=Some_inj Recorded. subst observed.
 unfold ProtocolRun.initial_run in Init,Old.
 have SameStart:=Some_inj (Logic.eq_trans (Logic.eq_sym Init) Old). subst base.
 have SameLog:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ Log D. subst entries.

 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have Last:=view_root uv. rewrite (S.root Snap) in Last.
 have Ended:u=C.current_values st by rewrite U /lane_store (Some_inj Last).
 clear U. subst u.
 have [_ [_ [Port Size]]]:=RFEffect.facts e Member.
 have Route:=RFAssertions.routed e Member.
 have Checked:=N.all_list_member _ _ _ _ all_routes_checked Route.
 have [Left Right]:=routed_operands Snap (path e) Checked.
 have Row:List.In (target (path e)) rows.
 { rewrite -all_targets. apply List.in_map. exact Route. }
 have LW:size (Store.acc (lhs (target (path e))) (C.current_values st))=width (target (path e)).
 { by rewrite Left fit_uint_low size_low. }
 have RW:size (Store.acc (rhs (target (path e))) (C.current_values st))=width (target (path e)).
 { by rewrite Right fit_uint_low size_low. }
 have Idx:List.In (index e) (iota 1 31).
 { rewrite -ReferenceLayout.indices. exact (List.in_map index lanes e Member). }
 have Eq:=proj1 (CheckerRowsExact.CheckerRowsExact.property_iff Snap _ Row LW RW) Compare On.
 rewrite Left Right Port Size (Values _ Idx) (fit_at_width _ _ (source_width _)) (RFEffect.effect Snap e Member) in Eq.
 exact (Logic.eq_sym Eq).
Qed.

Inductive latest_row (u w:Store.t) (past:seq Store.t):seq Store.t ->Prop:=
 |observe:RFJointActive.valid u ->latest_row u w past (u::w::past)
 |gap a rest:is_zero (Store.acc 11610%num a)=true ->latest_row u w past rest ->
   latest_row u w past (a::rest).
Definition seen choices inputs start e stores:=forall u w past small ret j rest,
 latest_row u w past stores ->
 generated_lo_run choices small=Some ret ->lo_assumptions_along choices small ->
 samples inputs=cat (samples small) (j::rest) ->
 ProtocolRun.initial_run choices small start ->
 logged choices start (samples small) (C.final_state ret) (u::w::past) ->
 checked e choices small ret.
Definition consumed choices inputs y w x past start:=forall e,List.In e lanes ->
 index e=to_nat (Store.acc 26367%num y) ->seen choices inputs start e (w::x::past).
Definition used choices inputs:=forall start xs final rest y w x past f,
 ProtocolRun.initial_run choices inputs start ->samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::w::x::past) ->
 CSRPortTransactionSlim.CSRPortTransactionSlim.fetched f y ->
 CSRPortLegalBits.CSRPortLegalBits.denied y=false ->RFJointGuardRead.selected y ->
 match f with RW | RS | RC=>consumed choices inputs y w x past start |_=>True end.
Section Prior.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Lemma history e start xs final stores:
 List.In e lanes ->ProtocolRun.initial_run choices inputs start ->
 logged choices start xs final stores ->
 forall j rest,samples inputs=cat xs (j::rest) ->seen choices inputs start e stores ->
 RFJointLastRead.recent e stores.
Proof.
 move=> Member Init Log. induction Log as [|prefix prev past i cur st Tail IH Eval Root].
 - move=> j rest Cut Need. exact Logic.I.
 move=> j rest Cut Need. cbn [RFJointLastRead.recent].
 case Off:(is_zero (Store.acc 11610%num (C.current_values st))).
 - apply (IH i (j::rest) ltac:(by rewrite Cut cat_rcons)).
   move=> u w before small ret k tail Prior.
   exact (Need _ _ _ _ _ _ _ (gap _ _ _ _ _ Off Prior)).
 destruct past as [|w older];first exact Logic.I.
 have NE:rcons prefix i<>[::].
 { move=> E. have Len:=f_equal (@size C.sample) E. rewrite size_rcons in Len. discriminate Len. }
 have [small [ret [Short [Legal [Eq First]]]]]:=RFJointTrapCut.prefix _ _ _ _ _ Run Along Cut NE.
 have Base:=proj2 (First start) Init.
 have D:=RFObservation.append _ _ _ _ _ _ _ _ Tail Eval Root.
 have Project:=RFJointTrapPC.replay _ _ _ _ _ _ _ Short Eq Base D.
 have Split:samples inputs=cat (samples small) (j::rest) by rewrite Eq.
 exact (single _ _ _ _ _ _ _ _ Short Base Project Member Off
   (Need _ _ _ _ _ _ _ (observe _ _ _ Off) Short Legal Split Base Project)).
Qed.
Theorem sufficient:used choices inputs ->RFJointGuardRead.required choices inputs.
Proof.
 move=> Need start xs final rest y w x past f Init At Log Fetch Allowed Select.
 have [p [s [i [view [Old [_ [Eq _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Cut:samples inputs=cat p (i::rest) by rewrite At Eq cat_rcons.
 have Bank:consumed choices inputs y w x past start ->RFJointLastRead.requested y (w::x::past).
 { move=> Read e Member Index.
   exact (history _ _ _ _ _ Member Init Old _ _ Cut (Read _ Member Index)). }
 have Seen:=Need _ _ _ _ _ _ _ _ _ Init At Log Fetch Allowed Select.
 destruct f;try exact Logic.I;exact (Bank Seen).
Qed.
End Prior.
End RFJointReadWitness.
Module RFJointReadSwitch.
Import RFJointGuardLedger RFJointIRQOperands CSRPortGuardPolicy.CSRPortGuardPolicy
 CSRPortOpcode.CSRPortOpcode CSRPortData.CSRPortData CSRPortALU.CSRPortALU
 ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone RFJointGuardSwitch.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Local Notation denied_guard:=CSRPortLegalBits.CSRPortLegalBits.denied.
Local Notation ctrl:=CSRPortSyncControl.CSRPortSyncControl.control.
Local Notation both:=CSRPortSyncEvents.CSRPortSyncEvents.both.
Local Notation fetch:=CSRPortTransactionSlim.CSRPortTransactionSlim.fetched.
Local Notation packet:=CSRPortTransactionSlim.CSRPortTransactionSlim.packet.
Section Runtime.
Context {choices inputs result start xs final rest y w x past}
 (Run:generated_lo_run choices inputs=Some result)
 (Init:LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] (head (C.zero_sample lo_module_0_ports) (samples inputs)) true=Some start)
 (At:samples inputs=xs++rest)
 (Log:RFObservation.logged choices start xs final (y::w::x::past)).
Hypothesis Demand:RFJointGuardRead.required choices inputs.
Lemma accepted accept b i f:
 i<64 ->i<>offset b ->fetch f y ->packet f x ->
 CSRPortPlainFrame.CSRPortPlainFrame.frame x y ->
 CSRPortSelectors.CSRPortSelectors.aligned x y ->
 CSRPortLegalBits.CSRPortLegalBits.privilege_prior x y ->denied_guard y=false ->
 FixedCSRXLen.FixedCSRXLen.rv64 y ->
 CSRPortRS1Prior.CSRPortRS1Prior.earlier accept (y::w::x::past) ->
 active x 77895%num=false ->active y 19315%num=false ->
 covered b i (w::x::past) ->switched b i x y (bit i (core b past)).
Proof.
 move=> N Other Fetch Packet Frame [Same [Len Width]] Priv Good Mode Earlier Clear Quiet Short.
 refine (ordinary b i x y f _ N Other Fetch Width Len Same Clear Quiet _).
 move=> Hit. have [Num [Writable [Ord _]]]:=supports b.
 have Addr:=CSRPortIRQRoute.CSRPortIRQRoute.selected_address _ _ Len Hit.
 have Loc:Store.acc 19671%num y=location b by rewrite Num.
 have D:Store.acc 78898%num x=location b by rewrite Same.
 have [Old Reads]:=previous_bits _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run At Init Log D Loc Mode (misa Run Init At Log) N Other Short.
 have [ValidX [Flush [Reset [Unit [WidthP [_ [_ [Zero _]]]]]]]]:=Frame.
 have [p [s [j [u [Before [Y [_ EvY]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [t [c [m [Prior [W _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
 have [z [r [k [v [Tail [X [_ EvX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Prior.
 have FY:=Fetch. rewrite Y in FY.
 have Y0:=RFJointIRQStep.actions u EvY.
 have [_ [_ [Imm _]]]:=CSRPortTransactionSlim.CSRPortTransactionSlim.align v m u f Y0 FY.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have [_ [Left Op]]:=CSRPortThreeView.CSRPortThreeView.ports Snap.
 have [En _]:=CSRPortIssueEnable.CSRPortIssueEnable.strobes Snap.
 change (Store.acc 76037%num (lane_store v)=C.fit (Fuint 7) (Store.acc 8366%num (lane_store v))) in Op.
 change (Store.acc 76039%num (lane_store v)=CSRPortThreeView.CSRPortThreeView.src (Store.acc 8356%num (lane_store v))) in Left.
 fold (lane_store v) in En. rewrite -X in Left Op En. rewrite -Y -X in Imm. rewrite -Y in Y0.
 have Tag:Store.acc 76037%num x=from_nat 7 (f3 f) by rewrite Op (proj2 Packet);destruct f.
 have L:size (Store.acc 76039%num x)= 64 by rewrite Left /CSRPortThreeView.CSRPortThreeView.src fit_uint_low size_low.
 have R0:size (Store.acc 30773%num y)= 64.
 { rewrite (proj1 (proj2 Y0)) /data. exact (CSRPortArithmetic.CSRPortArithmetic.width _). }
 have Src:=RFJointIRQOrigin.operand_source Run Init At Log f Fetch Packet.
 have Sel:RFJointGuardRead.selected y.
 { right. exists b. exact Hit. }
 have Need:=Demand start xs final rest y w x past f Init At Log Fetch Good Sel.
 have GPR:=RFJointGuardRead.source _ _ _ _ _ _ _ _ _ f Init Log Need Src.
 have Reg:RFJointIRQStep.input i f x y.
 { destruct f;try exact Logic.I;exact (f_equal (bit i) GPR). }
 refine (conj _ (conj _ (conj Tag (conj Imm (conj L (conj R0 (conj Reg (conj Old (conj Reads Zero))))))))).
 - have Legal:CSRPortPlainEnable.CSRPortPlainEnable.privileged x (address b).
   { split;first exact WidthP. unfold CSRPortLegalBits.CSRPortLegalBits.privilege_prior in Priv.
     rewrite Priv -Addr. exact Good. }
   have Armed:=CSRPortPlainEnable.CSRPortPlainEnable.legal x _ f
    (conj ValidX (conj Flush Reset)) Legal Ord Unit Tag (Logic.eq_trans Same Addr).
   have Data:=proj1 (RFJointIRQStep.actions v EvX). rewrite -X in Data.
   have Ctrl:Store.acc 79019%num x=CSRPortIssueEnable.CSRPortIssueEnable.control x by rewrite En Data.
   by rewrite /CSRPortIRQRoute.CSRPortIRQRoute.writing /CSRPortData.CSRPortData.active Reset Ctrl Armed.
 rewrite Y in Addr Good |- *.
 by rewrite (CSRPortPermission.CSRPortPermission.access (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u) f _ Writable Addr) Good.
Qed.

Theorem dispatch accept b i:
 i<64 ->i<>offset b ->RFJointIRQOrigin.decoded accept y w x past ->ctrl x y ->
 covered b i (w::x::past) ->switched b i x y (bit i (core b past)).
Proof.
 move=> N Other [Inactive Enabled] Control Short.
 have [p [s [a [u [Before [Y _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [t [c [m [Prior _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
 have [z [r [k [v [Tail [X [_ EvX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Prior.
 have SV:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 case:(CSRPortPlainIdle.CSRPortPlainIdle.classify y)=>[Off|[f Fetch]].
 - apply (event_step Init Log b i N Other).
   have Idle:=Inactive Off. rewrite X in Idle Control |- *. rewrite Y in Off Control |- *.
   exact (CSRPortSyncEvents.CSRPortSyncEvents.on_event SV SU Idle
      (CSRPortSyncEvents.CSRPortSyncEvents.unrelated _ Off) (proj1 Control)).
 have [Packet [Frame [Aligned [Priv Allowed]]]]:=Enabled f Fetch.
 case:(CSRPortSyncCells.CSRPortSyncCells.decide y)=>[Sel|Outside].
 - case Bad:(denied_guard y).
   + apply (event_step Init Log b i N Other). rewrite X Y in Aligned Frame Priv Control |- *.
     rewrite Y in Fetch Bad.
     exact (CSRPortSyncControl.CSRPortSyncControl.refuse SV SU f (RFJointIRQStep.actions v EvX)
       Fetch Aligned Frame Priv Bad Control).
   have [Mode Earlier]:=Allowed Bad.
   have [Clear Quiet]:=proj2 Control f Fetch (CSRPortSyncControl.CSRPortSyncControl.legal y f Sel
     (proj1 (proj2 Aligned)) Bad).
   exact (accepted accept b i f N Other Fetch Packet Frame Aligned Priv Bad Mode Earlier
     Clear (Quiet (proj1 Fetch)) Short).
 apply (event_step Init Log b i N Other).
 rewrite X Y in Aligned Control |- *. rewrite Y in Fetch Outside.
 exact (CSRPortSyncControl.CSRPortSyncControl.remote SV SU f Fetch Aligned Control Outside).
Qed.
Theorem step accept b i:
 i<64 ->i<>offset b ->RFJointIRQOrigin.decoded accept y w x past ->ctrl x y ->
 covered b i (w::x::past) ->covered b i (y::w::x::past).
Proof.
 move=> N Other Dec Control Short.
 have Agree:=dispatch accept b i N Other Dec Control Short.
 have Warm:=RFJointIRQPrior.warm Run At Log.
 have Eq:bit i (core b past)=bit i (spec b (w::x::past)).
 { change (bit i (core b past)=bit i (retire b w (spec b (x::past)))).
   rewrite /retire Warm. exact Short. }
 change (bit i (execute b x (core b past))=bit i (report b y (spec b (w::x::past)))).
 rewrite /bit /execute /report (from_spec b _ _ _ N). unfold bit in Eq. rewrite -Eq.
 case Reset:(CSRPortTrapLogic.CSRPortTrapLogic.reset x);last by rewrite (from_dut _ _ _ _ N).
 have Empty:=RFJointIRQStep.initial_ex Run At Log Reset.
 have NoneHere:issued b x=None.
 { destruct b.
   - change (CSRPortGuardIntent.Instructions.mtvec_issue x=None).
     by rewrite /CSRPortGuardIntent.Instructions.mtvec_issue Reset.
   change (CSRPortGuardIntent.Instructions.mepc_issue x=None).
   by rewrite /CSRPortGuardIntent.Instructions.mepc_issue Reset. }
 rewrite /switched NoneHere Empty in Agree. rewrite Empty. exact Agree.
Qed.
End Runtime.
End RFJointReadSwitch.
Module RFJointLaneDelegation.
Import RFJointMedelegCausal.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone ProtocolRun CSRPortOpcode.CSRPortOpcode
 CSRPortData.CSRPortData CSRPortGuardPolicy.CSRPortGuardPolicy CSRPortGuardIntent.Instructions
 CSRPortSyncCells.CSRPortSyncCells CSRPortReserved.CSRPortReserved RFJointMedelegHistory.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Local Notation history:=RFJointMedeleg.issue.
Section Reduction.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution)
 (accept:RFJoint.rule).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Demand:RFJointGuardRead.required choices inputs.
Hypothesis Events:windows choices inputs (RFJointEventUses.uses choices).
Hypothesis Earlier:windows choices inputs (fun start path _ _ final _ _=>
 RFJointIRQClosure.before choices accept start path final).
Hypothesis Modes:windows choices inputs (RFJointIRQClosure.mode choices accept).

Lemma next:windows choices inputs
 (CSRPortGroupClose.CSRPortGroupClose.need history invGuard choices accept).
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB Short Prior.
 pose x:=lane_store v. pose y:=lane_store u.
 have [st [_ [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
 have [past [Old _]]:=RFObservation.from_history _ _ _ _ _ Hist.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Old EX (view_root v).
 have B:=RFObservation.append _ _ _ _ _ j s1 _ A ltac:(by rewrite size_rcons) (view_root w).
 have D:=RFObservation.append _ _ _ _ _ k s2 _ B ltac:(by rewrite !size_rcons) (view_root u).
 have Seq:samples inputs=cat (rcons (rcons (rcons xs i) j) k) tail by rewrite Cut !cat_rcons.

 have [Inactive Decode]:=RFJointEventUses.actual choices inputs result accept Run Along Events Earlier Modes
   _ _ _ _ _ _ _ _ Init Seq D.
 have SV:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 case:(CSRPortPlainIdle.CSRPortPlainIdle.classify y)=>[Off|[f Fetch]].
 - exact (blocked x y (Inactive Off) (CSRPortSyncEvents.CSRPortSyncEvents.unrelated _ Off)).
 have [Packet [Frame [[Same [Len Width]] [Priv Allowed]]]]:=Decode f Fetch.
 case Hit:(CSRPortWritePolicy.CSRPortWritePolicy.hit y 770);last exact (foreign SU x f Fetch Width Len Same Hit).
 case Bad:(CSRPortLegalBits.CSRPortLegalBits.denied y).
 - have [_ [_ [_ [_ [Wide _]]]]]:=Frame.
   have [Off Closed]:=CSRPortSoftware.CSRPortSoftware.denied_inputs SV SU f
      (RFJointIRQStep.actions v EX) Fetch Same Wide Priv Bad.
   exact (blocked x y (or_intror Off) (or_intror Closed)).
 have [Mode EarlierGPR]:=Allowed Bad.
 have Sel:List.In 770 addresses by unfold addresses;cbn [List.In];repeat first [left;reflexivity|right].
 have Selected:selected y:=ex_intro _ 770 (conj Sel Hit).
 have Addr:Store.acc 19671%num y=CSRPortUniform.CSRPortUniform.addr CSRPortUniform.CSRPortUniform.UMedeleg:=
   CSRPortPlainAccess.CSRPortPlainAccess.selected_address y 770 Len Hit.
 have L:=RFJointMedeleg.linked_cell v w u (proj1 Prior) WB.
 have DX:=CSRPortUniform.CSRPortUniform.dut SV CSRPortUniform.CSRPortUniform.UMedeleg.
 have RY:=CSRPortUniform.CSRPortUniform.reference SU CSRPortUniform.CSRPortUniform.UMedeleg.
 have Full:CSRPortOldBank.CSRPortOldBank.old x (Store.acc 19671%num y) =
   FixedCSRReadResult.FixedCSRReadResult.visible y (Store.acc 19671%num y).
 { rewrite Addr. exact (Logic.eq_trans DX (Logic.eq_sym (Logic.eq_trans RY L))). }
 have OldReg:CSRPortOldBank.CSRPortOldBank.prior x y f by destruct f;try exact Logic.I;exact Full.
 have Need:=Demand _ _ _ _ _ _ _ _ f Init Seq D Fetch Bad (or_introl Hit).
 have GPR:=RFJointGuardRead.source _ _ _ _ _ _ _ _ _ f Init D Need
    (RFJointIRQOrigin.operand_source Run Init Seq D f Fetch Packet).
 have Compressed:=RFJointGuardSwitch.misa Run Init Seq D.
 have Read:=old_read SV SU f Selected Same Mode Compressed GPR OldReg.
 have Match:=CSRPortTransactionSlim.CSRPortTransactionSlim.transaction v w u f
    (RFJointIRQStep.actions v EX) (RFJointIRQStep.actions u WB) Fetch Packet Read.
 have [Writable Ordinary]:=supported 770 Sel.
 have Armed:=CSRPortSoftware.CSRPortSoftware.normal SU x f 770 Frame Match Priv Bad Writable Ordinary.
 have Hold:=CSRPortPhysicalEvidence.CSRPortPhysicalEvidence.unmasked_dut v
   CSRPortUniform.CSRPortUniform.UMedeleg (Logic.eq_trans Same Addr).
 have Keep:=CSRPortSoftware.CSRPortSoftware.passive x y f 770 76591%num Frame Read (fun _ _=>Hold).
 have Ref:=proj2 (proj2 (CSRPortGuardShapeHistory.CSRPortGuardShapeHistory.actual v w u _ start xs Init Trace EX Mid WB)).
 have Link:Store.acc 21023%num y=read x 76591%num:=Logic.eq_trans
    (CSRPortPhysical.CSRPortPhysical.current SU CSRPortPhysical.CSRPortPhysical.RMedeleg) L.
 have Shape:=eq_ind _ (CSRPortGuardShape.CSRPortGuardShape.shape exc_mask) Ref _ Link.
 have [E0 E1]:=CSRPortDelegationShape.CSRPortDelegationShape.exception (Store.acc 76591%num x) _ Shape Ref.
 have Limits:limits x y f 770 76591%num EXC 21023%num.
 { unfold limits. move=> _. case:(CSRPortPlainAccess.CSRPortPlainAccess.requests_write f y);first exact (E1 _). exact E0. }
 have No:=CSRPortFaultCommitted.CSRPortFaultCommitted.regular SU f Fetch
    (CSRPortSyncControl.CSRPortSyncControl.legal y f Selected Len Bad).
 have Align:=RFJointEventUses.aligned _ _ Events _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB.
 have Clear:active x 77895%num=false.
 { have Pulse:=CSRPortTrapPulse.CSRPortTrapPulse.transfer v w u Align.
   change (active x 77895%num=(active y 11610%num && active y 19315%num)) in Pulse. by rewrite Pulse No andbF. }
 exact (GuardCells.slot x y f 770 76591%num EXC 21023%num medeleg_issue medeleg_reference
    (fun z H Clear0=>CSRPortGuardRoute.CSRPortGuardRoute.medeleg_ref z f (proj1 H) Clear0 (proj2 H))
    (CSRPortGuardRoute.CSRPortGuardRoute.medeleg_dut x y)
    Fetch (conj Same (conj Len Width)) Clear No Armed Keep Limits).
Qed.

Lemma antecedent:windows choices inputs (fun _ _ s0 s1 _ _ _=>invGuard (Some s0) s1).
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB.
 have Short:=Earlier _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB.
 exact (CSRPortGroupClose.CSRPortGroupClose.before history invGuard idle nextGuard choices accept inputs result
    Run next _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB Short).
Qed.
Theorem delegation:windows choices inputs RFJointGuardSwitch.needed.
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB Live Trap NonM.
 have Prior:=antecedent _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB.
 have Link:=RFJointMedeleg.linked_cell v w u (proj1 Prior) WB.
 have Cur:=CSRPortPhysical.CSRPortPhysical.current (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u)
   CSRPortPhysical.CSRPortPhysical.RMedeleg.
 have Equal:Store.acc 21023%num (lane_store u)=norm (Store.acc 76591%num (lane_store v)):=Logic.eq_trans Cur Link.
 by rewrite Equal.
Qed.
Lemma requests:windows choices inputs (CSRPortGroupWalk.CSRPortGroupWalk.check history).
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB.
 exact (next _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB
   (Earlier _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB)
   (antecedent _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB)).
Qed.
Import CSRPortResetFacts.CSRPortResetFacts.
Theorem row30:
 lo_assert_backend_wbu_checker_checker_assert_57_30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result).
Proof.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := CSRPortResetRun.CSRPortResetRun.empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_57_30.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_30_enable lo_assert_30_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_medeleg (9997%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.

   have Req:=CSRPortGroupWalk.CSRPortGroupWalk.walk history idle choices inputs result Run Positive requests.
   exact (RFJointMedeleg.assertion30 choices inputs result Run Along
     (CSRPortResetLift.CSRPortResetLift.restore history RFJointMedeleg.source_gates restore_gate choices inputs result Run Positive Req)).
Qed.
End Reduction.
End RFJointLaneDelegation.
Module RFJointLaneTraps.
Import RFJointGuardTraps.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortPCPulse.CSRPortPCPulse
 CSRPortData.CSRPortData RFJointGuardLedger RFJointGuardSwitch.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Local Notation ctrl:=CSRPortSyncControl.CSRPortSyncControl.control.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Section Reduction.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution)
 (accept:RFJoint.rule).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Demand:RFJointGuardRead.required choices inputs.
Hypothesis Events:windows choices inputs (RFJointEventUses.uses choices).
Hypothesis Earlier:windows choices inputs (fun start path _ _ final _ _=>
 RFJointIRQClosure.before choices accept start path final).
Hypothesis Modes:windows choices inputs (RFJointIRQClosure.mode choices accept).

Hypothesis Row77:checks choices inputs.
Lemma control:windows choices inputs (fun _ _ _ _ _ x y=>ctrl x y).
Proof.
 move=> start prefix a j k rest older s0 s1 s2 v w u Init Split Exec EX Mid WB.
 pose x:=lane_store v. pose y:=lane_store u.
 have Align:=RFJointEventUses.aligned _ _ Events
   _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have [Warm [_ [_ [Trap Decision]]]]:=CSRPortEventCold.CSRPortEventCold.actual
   _ _ _ Run _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have [Active NoIRQ]:=Trap Align.
 have XL:=CSRPortTrapHistory.CSRPortTrapHistory.actual _ _ _ Run
   _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have Prev:=Earlier _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have Mode:=Modes _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB Prev.
 have D:=RFJointLaneDelegation.delegation choices inputs result accept Run Along Demand Events Earlier Modes _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have Match:=proj1 (RFJointGuardTraps.exact_traps choices inputs result Run Along) Row77
   _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have SV:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 change (active x 77895%num=(active y 11610%num && active y 19315%num)) in Active.
 change (ctrl x y).
 split.
 - case Live:(active y 11610%num);last first.
   { left. split;first by rewrite Active Live. by rewrite Live. }
   case Fault:(active y 19315%num);last first.
   { left. split;first by rewrite Active Fault andbF. exact (fun _=>Fault). }
   right. split;first exact (Warm Live). split;first exact Live.
   have Same:=destination SV SU Align (NoIRQ Live) Live (Mode Live) (D Live Fault).
   have Sel:=Logic.eq_trans Same (CSRPortEventSignal.CSRPortEventSignal.delegated y (XL Live Fault)).
   have Actual:active x 77895%num=true by rewrite Active Live Fault.
   have Raised:=Logic.eq_trans (Logic.eq_sym Decision) Fault.
   exact (conj (proj1 Align Live) (conj (NoIRQ Live) (conj Actual
      (conj Raised (conj Sel (conj (XL Live Fault) (Match Live Fault))))))).
 move=> f Fetch Allowed.
 have Good:active y 19315%num=false:=CSRPortFaultCommitted.CSRPortFaultCommitted.regular SU f Fetch Allowed.
 split;first by rewrite Active Good andbF. exact (fun _=>Good).
Qed.
Import RFPortJointWindow.
Lemma inductive_bit b i start:ProtocolRun.initial_run choices inputs start ->
 i<64 ->i<>offset b ->
 forall stores xs final rest,RFObservation.logged choices start xs final stores ->
 samples inputs=xs++rest ->covered b i stores.
Proof.
 move=> Init N Other. elim=>[|y stores IH] xs final rest Log At;first reflexivity.
 destruct stores as [|w [|x past]].
 - exact (cold Init _ _ _ _ _ Log Logic.eq_refl).
 - exact (cold Init _ _ _ _ _ Log Logic.eq_refl).
 have [p [prev [a [u [Before [_ [Y _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Split:samples inputs=p++a::rest by rewrite At Y cat_rcons.
 have Prior:=IH p prev (a::rest) Before Split.
 have Decode:=RFJointEventUses.actual choices inputs result accept Run Along Events Earlier Modes
    _ _ _ _ _ _ _ _ Init At Log.
 have Ctrl:ctrl x y.
 { have [pre [s [r [s0 [m [s1 [k [v [wv [uv [X [W [U [Seq [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
     RFJointThree.window _ _ _ _ _ _ _ _ _ _ At Log.
   subst x w y. exact (control _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu). }
 exact (RFJointReadSwitch.step Run Init At Log Demand _ b i N Other Decode Ctrl Prior).
Qed.
Theorem reduce b:
 CheckerRows.CheckerRows.property (line b) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result)
 <->RFJointGuardSwitch.only_mask choices inputs result b.
Proof.
 refine (iff_trans (run_iff b _ _ _ Run) _).
 split;move=> Rows start stores state Init Log Root On.
 - exact (necessary b stores (Rows start stores state Init Log Root On)).
 move=> i N.
 apply (proj1 (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _)).
 case:(boolP (i==offset b))=>[/eqP ->|Other].
 - have Last:=proj2 (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _)
     (Rows start stores state Init Log Root On).
   rewrite Last. elim:(samples_at_output stores)=>[|entry tail IH];first reflexivity.
   cbn [LatestVisibleWrite.latest]. by rewrite raw_reference IH.
 rewrite -(dut_bit _ _ _ N) -(ref_output _ _ _ N).
 exact (inductive_bit b i start Init N (fun E=>negP Other (introT eqP E))
     _ _ _ [::] Log (Logic.eq_sym (cats0 _))).
Qed.

End Reduction.
Section Joint.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution)
 (accept:RFJoint.rule).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Demand:RFJointGuardRead.required choices inputs.
Hypothesis Events:windows choices inputs (RFJointEventUses.uses choices).
Hypothesis Earlier:windows choices inputs (fun start path _ _ final _ _=>
 RFJointIRQClosure.before choices accept start path final).
Hypothesis Modes:windows choices inputs (RFJointIRQClosure.mode choices accept).
(* Trap observations are original row 77 on actual prefixes and are
   retained on both sides. Only the Guard rows are evaluated at the end. *)
Theorem joint:
 (checks choices inputs /\
  lo_assert_backend_wbu_checker_checker_assert_54_33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) /\
  lo_assert_backend_wbu_checker_checker_assert_50_37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result))
 <-> (checks choices inputs /\ RFJointGuardMaskLast.scope false choices inputs result /\
     RFJointGuardMaskLast.scope true choices inputs result).
Proof.
 have M PC b:=iff_trans (reduce choices inputs result accept Run Along Demand Events Earlier Modes PC b)
     (RFJointGuardMaskLast.equivalent b choices inputs result).
 split;move=> [PC [E T]].
 - exact (conj PC (conj (proj1 (M PC false) E) (proj1 (M PC true) T))).
 exact (conj PC (conj (proj2 (M PC false) E) (proj2 (M PC true) T))).
Qed.
End Joint.
End RFJointLaneTraps.
Module RFJointActiveRows.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples RFJointGuardEarlier.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Section All.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq (seq bool))) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Events:windows choices inputs (RFJointEventUses.uses choices).
Hypothesis Mode:modes choices inputs.
Lemma narrow:modes choices inputs ->
 windows choices inputs (RFJointIRQClosure.mode choices RFJointGuardRead.active_only).
Proof. move=> M start xs i j k rest prev s0 s1 s2 v w u Init Split Trace EX Mid WB _.
 exact (M _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB). Qed.
Theorem joint:
 (RFJointGuardRead.required choices inputs /\ RFJointGuardTraps.checks choices inputs /\
  lo_assert_backend_wbu_checker_checker_assert_57_30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) /\
  lo_assert_backend_wbu_checker_checker_assert_54_33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) /\
  lo_assert_backend_wbu_checker_checker_assert_50_37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result))
 <-> (RFJointGuardRead.required choices inputs /\ RFJointGuardTraps.checks choices inputs /\
      RFJointGuardMaskLast.scope false choices inputs result /\
      RFJointGuardMaskLast.scope true choices inputs result).
Proof.
 split.
 - move=> [Old [PC [_ Both]]]. split;first exact Old.
   exact (proj1 (RFJointLaneTraps.joint choices inputs result RFJointGuardRead.active_only Run Along Old Events
      (RFJointGuardRead.marker choices inputs) ((narrow Mode))) (conj PC Both)).
 move=> [Old [PC Masks]].
 have Past:=RFJointGuardRead.marker choices inputs.
 have Both:=proj2 (RFJointLaneTraps.joint choices inputs result RFJointGuardRead.active_only Run Along Old Events Past ((narrow Mode))) (conj PC Masks).
 have Row:=RFJointLaneDelegation.row30 choices inputs result RFJointGuardRead.active_only Run Along Old Events Past ((narrow Mode)).
 exact (conj Old (conj PC (conj Row (proj2 Both)))).
Qed.
End All.
End RFJointActiveRows.
Module RFJointLaneMode.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortModeTime.CSRPortModeTime CSRPortModeLogic.CSRPortModeLogic
 CSRPortModeHistory.CSRPortModeHistory CSRPortReturnBoundary.CSRPortReturnBoundary.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Local Notation modes:=RFJointGuardEarlier.modes.
Local Notation previous:=RFJointGuardRead.required.
Local Notation events:=RFJointEventUses.uses.
Local Notation relation_mode:=CSRPortLegalBits.CSRPortLegalBits.privilege_prior.
(* Only a committed nonfaulting return consumes these bits.  At the
   last edge, its new mode cannot feed an older control or this update. *)
Definition restored x y:=
 active x 76042%num=false ->active y 11610%num=true ->active y 19315%num=false ->
 (CSRPortPlainOther.CSRPortPlainOther.unrelated y \/ Store.acc 8366%num x=zeros 7) ->
 if machine y then mpp (Store.acc 76599%num x)=mpp (Store.acc 21061%num y)
 else if supervisor y then spp (Store.acc 76599%num x)=spp (Store.acc 21061%num y)
 else True.
Definition returns choices inputs:= windows choices inputs (fun _ path _ _ _ x y=>
 size path<size (samples inputs) -> restored x y).
Lemma project choices inputs small rest check:
 samples inputs=cat (samples small) rest ->
 (forall base,ProtocolRun.initial_run choices small base <-> ProtocolRun.initial_run choices inputs base) ->
 windows choices inputs check ->windows choices small check.
Proof.
 move=> Cut Init W start xs a b c t prev s0 s1 s2 v w u First Parts History EX Mid WB.
 refine (W start xs a b c (cat t rest) prev s0 s1 s2 v w u
   (proj1 (Init start) First) _ History EX Mid WB).
 by rewrite Cut Parts -catA.
Qed.
Lemma bound inputs xs i j k tail:
 samples inputs=cat xs (i::j::k::tail) ->
 size (rcons (rcons (rcons xs i) j) k)<=size (samples inputs).
Proof.
 move=> Cut. have Span:samples inputs=cat (rcons (rcons (rcons xs i) j) k) tail by rewrite Cut !cat_rcons.
 by rewrite Span mathcomp.ssreflect.seq.size_cat leq_addr.
Qed.
Lemma cut_restored choices inputs small last rest:
 samples inputs=cat (samples small) (last::rest) ->
 (forall base,ProtocolRun.initial_run choices small base <-> ProtocolRun.initial_run choices inputs base) ->
 returns choices inputs ->
 windows choices small (fun _ _ _ _ _ x y=>restored x y).
Proof.
 move=> Cut First Old start xs i j k tail prev s0 s1 s2 v w u Init Split History EX Mid WB.
 have X:=project choices inputs small (last::rest) _ Cut First Old _ _ _ _ _ _ _ _ _ _ v w u Init Split History EX Mid WB.
 apply X. apply (leq_ltn_trans (bound _ _ _ _ _ _ Split)).
 rewrite Cut mathcomp.ssreflect.seq.size_cat.
 change (size (samples small)<size (samples small)+(size rest).+1).
 by rewrite addnS ltnS leq_addr.
Qed.
Section Update.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis GPR:previous choices inputs.
Hypothesis Events:windows choices inputs (events choices).
Hypothesis Old:modes choices inputs.
Hypothesis Bits:windows choices inputs (fun _ _ _ _ _ x y=>restored x y).
Lemma update:windows choices inputs invariant.
Proof.
 apply (CSRPortModeConditions.CSRPortModeConditions.walk _ _ _ Run).
 apply (CSRPortModeRetire.CSRPortModeRetire.controls _ _ _ Run).
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB Clear.
 have Align:=RFJointEventUses.aligned _ _ Events
     _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB.
 split;first exact Align. split.
 - move=> Live Fault.
   have Ready:=RFJointLaneDelegation.antecedent choices inputs result RFJointGuardRead.active_only
      Run Along GPR Events (RFJointGuardRead.marker choices inputs)
      (RFJointActiveRows.narrow choices inputs Old)
      _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB.
   have Link:=RFJointMedeleg.linked_cell v w u (proj1 Ready) WB.
   have Cur:=CSRPortPhysical.CSRPortPhysical.current (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u)
      CSRPortPhysical.CSRPortPhysical.RMedeleg.
   exact (Logic.eq_sym (Logic.eq_trans Cur Link)).
 move=> Live Normal Issued.
 have Cmd:=RFJointEventUses.instruction _ _ Events
     _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB Live Normal.
 have Saved:=Bits _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB Clear Live Normal Issued.
 unfold packet. unfold CSRPortCommandAlignment.CSRPortCommandAlignment.instruction in Cmd.
 case:(machine (lane_store u)) in Cmd Saved |- *.
 - exact (conj (proj1 Cmd) (conj (proj2 Cmd) Saved)).
 case:(supervisor (lane_store u)) in Cmd Saved |- *;last exact Cmd.
 exact (conj (proj1 Cmd) (conj (proj2 Cmd) Saved)).
Qed.
End Update.
Definition limited choices inputs n := windows choices inputs (fun _ path _ _ _ x y=>
 size path<=n ->active y 11610%num=true ->relation_mode x y).
Section Walk.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis GPR:previous choices inputs.
Hypothesis Events:windows choices inputs (events choices).
Hypothesis Bits:returns choices inputs.
Lemma shorter n small tail:
 samples inputs=cat (samples small) tail ->
 (forall base,ProtocolRun.initial_run choices small base <-> ProtocolRun.initial_run choices inputs base) ->
 size (samples small)<=n ->limited choices inputs n -> modes choices small.
Proof.
 move=> Cut First Len Old start xs i j k rest prev s0 s1 s2 v w u Init Split Trace EX Mid WB.
 exact (project _ _ _ _ _ Cut First Old _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB
    (leq_trans (bound _ _ _ _ _ _ Split) Len)).
Qed.
Lemma bounded n:limited choices inputs n.
Proof.
 elim:n=>[|n IH].
 - move=> start xs i j k rest prev s0 s1 s2 v w u Init Split Trace EX Mid WB Bound.
   rewrite size_rcons in Bound. discriminate Bound.
 move=> start xs. case/lastP:xs=>[|xs h].
 - move=> i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Bound Live.
   change (Some start=Some older) in Trace. have Eq:=Some_inj Trace. subst older.
   have [_ Cold]:=startup v w u _ Init EX Mid. by rewrite Cold in Live.
 - rewrite !size_rcons.
   move=> i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Bound Live.
   unfold ProtocolRun.execute in Trace. rewrite -cats1 LoFormalCircuit.LoFormalCircuit.execute_samples_append add0n in Trace.
   case Pre:(LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num xs start)=>[before|] in Trace;last discriminate.
   cbn [LoFormalCircuit.LoFormalCircuit.execute_samples] in Trace.
   case Ev:(LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] before h false)=>[next|] in Trace;last discriminate.
   change (Some next=Some older) in Trace. have Eq:=Some_inj Trace. subst next.
   have [p _]:=successful_edge_view _ _ _ _ _ Ev.
   have Was:samples inputs=cat xs (h::i0::i1::i2::rest).
   { by rewrite Split -cats1 -mathcomp.ssreflect.seq.catA. }

   pose path:=rcons (rcons (rcons xs h) i0) i1.
   have Cut:samples inputs=cat path (i2::rest) by rewrite /path !cat_rcons.
   have NE:path<>[::].
   { move=> E. have Q:=f_equal (@size C.sample) E. rewrite /path size_rcons in Q. discriminate Q. }
   have [small [ret [Tiny [Legal [EqS First]]]]]:=RFJointTrapCut.prefix _ _ _ _ _ Run Along Cut NE.
   have Crop:samples inputs=cat (samples small) (i2::rest) by rewrite EqS.
   have Len:size (samples small)<=n.
   { rewrite EqS /path !size_rcons. move:Bound. by rewrite !size_rcons ltnS. }
   have Previous:=shorter _ _ _ Crop First Len IH.
   have Prior:=update choices small ret Tiny Legal (RFJointGuardRead.pfx _ _ _ _ Crop First GPR)
     (project _ _ _ _ _ Crop First Events) Previous (cut_restored _ _ _ _ _ Crop First Bits).
   have End:samples small=cat xs (h::i0::i1::[::]) by rewrite EqS /path -!cats1 -!mathcomp.ssreflect.seq.catA.
   have [_ Val]:=Prior _ _ _ _ _ _ _ _ _ _ p v w (proj2 (First start) Init) End Pre Ev EX Mid.
   change (relation (lane_store v) (lane_store u)).
   by rewrite /relation (carry_dut p v) (carry_ref w u).
Qed.
Theorem mode:modes choices inputs.
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Split Trace EX Mid WB.
 exact (bounded _ _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB (bound _ _ _ _ _ _ Split)).
Qed.
End Walk.
End RFJointLaneMode.
Module RFJointGuardEffective.
Import RFJointGuardLedger RFJointGuardMaskLast RFJointGuardSwitch RFJointIRQOperands
 ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortGuardPolicy.CSRPortGuardPolicy
 CSRPortData.CSRPortData CSRPortALU.CSRPortALU CSRPortDecode.CSRPortDecode.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Local Notation strobe:=CSRPortIRQRoute.CSRPortIRQRoute.strobe.
Local Notation hit:=CSRPortWritePolicy.CSRPortWritePolicy.hit.
Definition use (change:option bool) old:=if change is Some v then v else old.
Definition combine (a b:option bool):option bool:=
 match a,b with
 |Some true,_ |_,Some true=>Some true
 |Some false,Some false=>Some false
 |_,_=>None end.
Lemma join a b old:use (combine a b) old=(use a old || use b old).
Proof. by destruct a as [[|]|],b as [[|]|],old. Qed.
(* Each command is evaluated as a function of just one old bit.
   None is the identity, so a younger RS/RC with a clear source
   cannot erase an earlier visible difference. *)
Definition effect i op:=match op with
 |Inactive=>Some false
 |Replace x=>Some (bit i x)
 |SetBits _ x=>if bit i x then Some true else None
 |ClearBits _ x=>if (i<size x)&& ~~bit i x then None else Some false end.
Definition changes i req:=match req with Slots a b c d e f=>
 combine (combine (combine (combine (combine (effect i a) (effect i b)) (effect i c))
   (effect i d)) (effect i e)) (effect i f) end.
Lemma replace i old flag src:
 use (effect i (CSRPortALU.CSRPortALU.enabled flag (Replace src))) old=result_bit i (CSRPortALU.CSRPortALU.enabled flag (Replace src)).
Proof. by case:flag. Qed.
Lemma rs i old flag src:
 use (effect i (CSRPortALU.CSRPortALU.enabled flag (SetBits old src))) (bit i old)=result_bit i (CSRPortALU.CSRPortALU.enabled flag (SetBits old src)).
Proof. case:flag;last reflexivity. cbn [enabled effect result_bit]. by case:(bit i src);case:(bit i old). Qed.
Lemma rc i old flag src:
 use (effect i (CSRPortALU.CSRPortALU.enabled flag (ClearBits old src))) (bit i old)=result_bit i (CSRPortALU.CSRPortALU.enabled flag (ClearBits old src)).
Proof. case:flag;last reflexivity. cbn [enabled effect result_bit].
 by case:((i<size src)&& ~~bit i src);case:(bit i old). Qed.
Lemma actual i x:use (changes i (ex_request x)) (bit i (Store.acc 76944%num x))=requested i (ex_request x).
Proof. cbn [ex_request changes requested]. by rewrite !join !replace !rs !rc. Qed.
Definition allow (flag:bool) e:=if flag then e else Some false.
Lemma enabled_effect i flag op:effect i (CSRPortALU.CSRPortALU.enabled flag op)=allow flag (effect i op).
Proof. by case:flag. Qed.
Definition setting i value:=if bit i value then Some true else None.
Definition clearing i value:=if (i<size value)&& ~~bit i value then None else Some false.
Definition from_sources i x:=
 let op:=Store.acc 76037%num x in
 let rs:=Store.acc 76039%num x in
 let imm:=expand (immediate (Store.acc 76035%num x)) in
 combine (combine (combine (combine (combine
  (allow (testL 7 1 (from_nat 1 1) op) (Some (bit i rs)))
  (allow (testL 7 2 (from_nat 2 2) op) (setting i rs)))
  (allow (testL 7 2 (from_nat 2 3) op) (clearing i rs)))
  (allow (testL 7 3 (from_nat 3 5) op) (Some (bit i imm))))
  (allow (testL 7 3 (from_nat 3 6) op) (setting i imm)))
  (allow (testL 7 3 (from_nat 3 7) op) (clearing i imm)).
Lemma sources i x:changes i (ex_request x)=from_sources i x.
Proof. cbn [ex_request changes]. rewrite !enabled_effect. reflexivity. Qed.
Local Notation reset:=CSRPortTrapLogic.CSRPortTrapLogic.reset.
Definition trap_priority b x:=~~b && active x 77895%num && ~~active x 77999%num.
Definition pc x:=run_binop Bcat 25 39 (Store.acc 78023%num x) (Store.acc 76034%num x).
Definition action b x:=
 if reset x then Some false else if trap_priority b x then Some (bit (offset b) (pc x))
 else if strobe x 10 (address b) then from_sources (offset b) x else None.
Lemma raw b x:issued b x=if reset x then None else
 if trap_priority b x then Some (Trap (pc x))
 else if strobe x 10 (address b) then Some (Software (ex_request x)) else None.
Proof.
 unfold issued,trap_priority,address. case:b;first reflexivity.
 rewrite /CSRPortGuardIntent.Instructions.mepc_issue /choose.
 by case:(active x 77895%num);case:(active x 77999%num).
Qed.
Lemma decoded a n:size a= 12 ->testR 12 12 (from_nat 12 n) a=true ->a=from_nat 12 n.
Proof.
 move=> Len. rewrite /testR /literal size_from_nat subnn zext0.
 set b:=from_nat 12 n. have B:size b= 12 by rewrite /b size_from_nat.
 change (~~is_zero (LoCircuit.LoCircuit.fit (Fuint 1)
 [::zext (maxn (size a) (size b)-size a) a == zext (maxn (size a) (size b)-size b) b])=true -> a=b).
 rewrite Len B maxnn subnn !zext0. case Eq:(a==b);first by move=>_;exact (eqP Eq). discriminate.
Qed.
Lemma address_from {choices phase states st te} (snap:S.snapshot choices phase states st te) b:
 let x:=C.current_values st in
 strobe x 10 (address b)=true ->Store.acc 78898%num x=location b.
Proof.
 move=> x.
 have [Port _]:=CSRPortThreeView.CSRPortThreeView.ports snap.
 have Len:size (Store.acc 78898%num x)= 12 by rewrite /x Port /CSRPortThreeView.CSRPortThreeView.adr fit_uint_low size_low.
 have En:=proj1 (CSRPortIssueEnable.CSRPortIssueEnable.strobes snap).
 have DW (s:Store.t) (w:bits):size (CSRPortIssueEnable.CSRPortIssueEnable.decoded_write s w)= 1.
 { unfold CSRPortIssueEnable.CSRPortIssueEnable.decoded_write. apply CSRPortPlainMatch.CSRPortPlainMatch.band_width. }
 have Width:size (Store.acc 79019%num x)= 1 by rewrite /x En DW.
 have Code:CSRPortWritePolicy.CSRPortWritePolicy.code 10 (address b) by destruct b;repeat split;reflexivity.
 rewrite /CSRPortIRQRoute.CSRPortIRQRoute.strobe (CSRPortWritePolicy.CSRPortWritePolicy.address _ _ _ Code Len).
 have L:size (run_binop (Bcomp Beq) 12 12 (Store.acc 78898%num x) (literal 12 (from_nat 12 (address b))))= 1.
 { by rewrite /run_binop fit_uint_low size_low. }
 rewrite (CSRPortWritePolicy.CSRPortWritePolicy.band _ _ Width L).
 move=> /andP[_ Hit]. have Eq:=decoded _ (address b) Len Hit.
 exact (Logic.eq_trans Eq (Logic.eq_sym (proj1 (supports b)))).
Qed.
Lemma one b choices start init xs final x past:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (x::past) ->
 use (action b x) (bit (offset b) (core b past))=
 use (issued_bit b (offset b) x) (bit (offset b) (core b past)).
Proof.
 move=> Init Log.
 rewrite /action /issued_bit raw. case:(reset x);first reflexivity.
 case:(trap_priority b x);first reflexivity.
 case Hit:(strobe x 10 (address b));last reflexivity.
 have [p [prev [sample [v [_ [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Adr:Store.acc 78898%num x=location b.
 { rewrite X in Hit |- *. exact (address_from (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) b Hit). }
 rewrite -(issued_old Init Log b Adr) -(sources (offset b) x). exact (actual _ _).
Qed.
Definition newest b:=LatestVisibleWrite.latest (action b) (fun a=>a) false.
Lemma replay b choices start init xs final stores:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final stores ->
 newest b stores=bit (offset b) (core b stores).
Proof.
 move=> Init Log. induction Log as [|p prev past j now st Tail IH Eval Root];first by destruct b.
 have D:=RFObservation.append _ _ _ _ _ _ _ _ Tail Eval Root.
 pose x:=C.current_values st.
 have N:offset b<64 by destruct b.
 have Old:=driven_history b (offset b) (x::x::past) N.
 have Head:=driven_history b (offset b) (x::x::x::past) N.
 change (use (action b x) (newest b past)=bit (offset b) (core b (x::past))).
 rewrite IH (one b _ _ _ _ _ _ _ Init D).
 change (bit (offset b) (core b past)=LatestVisibleWrite.latest (issued_bit b (offset b)) (fun a=>a) false past) in Old.
 change (bit (offset b) (core b (x::past))=use (issued_bit b (offset b) x)
   (LatestVisibleWrite.latest (issued_bit b (offset b)) (fun a=>a) false past)) in Head.
 by rewrite Head Old.
Qed.
Lemma at_output b choices start init xs final stores:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final stores ->
 newest b (behead (behead stores))=RFJointGuardMaskLast.last b (offset b) stores.
Proof.
 move=> Init Log.
 have B:offset b<64 by destruct b.
 rewrite -(driven_history _ _ _ B).
 destruct stores as [|y [|w past]];[destruct b;reflexivity|destruct b;reflexivity|].
 have [p [s [i [u [Before _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [t [j [v [Tail _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
 exact (replay b _ _ _ _ _ _ Init Tail).
Qed.
Definition scope b choices inputs result:=
 forall start stores state,ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 CheckerRows.CheckerRows.enabled (RFJointGuardLedger.line b) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state ->
 newest b (behead (behead stores))=retained b stores.
Theorem exact_scope b choices inputs result:
 RFJointGuardMaskLast.scope b choices inputs result <->scope b choices inputs result.
Proof.
 split;move=> H start stores state Init Log Root On.
 - exact (Logic.eq_trans (at_output b _ _ _ _ _ _ Init Log) (H _ _ _ Init Log Root On)).
 exact (Logic.eq_trans (Logic.eq_sym (at_output b _ _ _ _ _ _ Init Log)) (H _ _ _ Init Log Root On)).
Qed.
End RFJointGuardEffective.

Module RFJointLaneUse.
Import CheckerRows.CheckerRows RFJointModeStatus.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Local Notation events:=RFJointEventUses.uses.
Section Family.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Events:windows choices inputs (events choices).
Lemma privilege:RFJointGuardRead.required choices inputs ->previous_bits choices inputs ->
 RFJointGuardEarlier.modes choices inputs.
Proof.
 move=> G S. exact (RFJointLaneMode.mode choices inputs result Run Along G Events
   (restored choices inputs result Run Along Events S)).
Qed.
Theorem joint:
 (previous_bits choices inputs /\ RFJointGuardRead.required choices inputs /\ RFJointGuardTraps.checks choices inputs /\
  lo_assert_backend_wbu_checker_checker_assert_57_30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) /\
  lo_assert_backend_wbu_checker_checker_assert_54_33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) /\
  lo_assert_backend_wbu_checker_checker_assert_50_37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result))
 <-> (previous_bits choices inputs /\ RFJointGuardRead.required choices inputs /\ RFJointGuardTraps.checks choices inputs /\
      RFJointGuardMaskLast.scope false choices inputs result /\
      RFJointGuardMaskLast.scope true choices inputs result).
Proof.
 split.
 - move=> [S Rows]. split;first exact S.
   exact (proj1 (RFJointActiveRows.joint choices inputs result Run Along Events
     (privilege (proj1 Rows) S)) Rows).
 move=> [S Scope]. split;first exact S.
 exact (proj2 (RFJointActiveRows.joint choices inputs result Run Along Events
   (privilege (proj1 Scope) S)) Scope).
Qed.
Theorem observations:
 (previous_bits choices inputs /\ RFJointReadWitness.used choices inputs /\ RFJointGuardTraps.checks choices inputs /\
  lo_assert_backend_wbu_checker_checker_assert_57_30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) /\
  lo_assert_backend_wbu_checker_checker_assert_54_33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) /\
  lo_assert_backend_wbu_checker_checker_assert_50_37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result))
 <-> (previous_bits choices inputs /\ RFJointReadWitness.used choices inputs /\ RFJointGuardTraps.checks choices inputs /\
      RFJointGuardMaskLast.scope false choices inputs result /\
      RFJointGuardMaskLast.scope true choices inputs result).
Proof.
 split.
 - move=> [S [Used Rows]].
   have Need:=RFJointReadWitness.sufficient choices inputs result Run Along Used.
   have H:=proj1 joint (conj S (conj Need Rows)).
   exact (conj S (conj Used (proj2 (proj2 H)))).
 move=> [S [Used Scope]].
 have Need:=RFJointReadWitness.sufficient choices inputs result Run Along Used.
 have H:=proj2 joint (conj S (conj Need Scope)).
 exact (conj S (conj Used (proj2 (proj2 H)))).
Qed.
End Family.
Section Link.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Theorem demanded_events:windows choices inputs (EventReplayDemand.conditions choices) ->
 (
 (previous_bits choices inputs /\ RFJointReadWitness.used choices inputs /\ RFJointGuardTraps.checks choices inputs /\
  lo_assert_backend_wbu_checker_checker_assert_57_30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) /\
  lo_assert_backend_wbu_checker_checker_assert_54_33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) /\
  lo_assert_backend_wbu_checker_checker_assert_50_37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result))
 <-> (previous_bits choices inputs /\ RFJointReadWitness.used choices inputs /\ RFJointGuardTraps.checks choices inputs /\
      RFJointGuardMaskLast.scope false choices inputs result /\
      RFJointGuardMaskLast.scope true choices inputs result)).
Proof.
 move=> E.
 exact (observations choices inputs result Run Along (EventReplayClients.combined _ _ E)).
Qed.
Theorem sources:windows choices inputs (EventReplayConsumed.conditions choices) ->
 (
 (previous_bits choices inputs /\ RFJointReadWitness.used choices inputs /\ RFJointGuardTraps.checks choices inputs /\
  lo_assert_backend_wbu_checker_checker_assert_57_30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) /\
  lo_assert_backend_wbu_checker_checker_assert_54_33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) /\
  lo_assert_backend_wbu_checker_checker_assert_50_37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result))
 <-> (previous_bits choices inputs /\ RFJointReadWitness.used choices inputs /\ RFJointGuardTraps.checks choices inputs /\
      RFJointGuardEffective.scope false choices inputs result /\
      RFJointGuardEffective.scope true choices inputs result)).
Proof.
 move=> E. refine (iff_trans (demanded_events (proj1 (EventReplayConsumed.equivalent _ _) E)) _).
 have P:=RFJointGuardEffective.exact_scope false choices inputs result.
 have Q:=RFJointGuardEffective.exact_scope true choices inputs result.
 split;move=> [Old [Uses [PC [Epc Vec]]]].
 - exact (conj Old (conj Uses (conj PC (conj (proj1 P Epc) (proj1 Q Vec))))).
 exact (conj Old (conj Uses (conj PC (conj (proj2 P Epc) (proj2 Q Vec))))).
Qed.
(* Necessity uses the actual current checker only.  The causal premises
   below are required solely to prove agreement of the other bits. *)
Theorem necessary b:
 CheckerRows.CheckerRows.property (RFJointGuardLedger.line b) choices
    (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) ->
 RFJointGuardEffective.scope b choices inputs result.
Proof.
 move=> Row. apply (proj1 (RFJointGuardEffective.exact_scope _ _ _ _)).
 apply (proj1 (RFJointGuardMaskLast.equivalent _ _ _ _)).
 move=> start stores state Init Log Root On.
 exact (RFJointGuardLedger.necessary b stores
   (proj1 (RFJointGuardLedger.run_iff b _ _ _ Run) Row _ _ _ Init Log Root On)).
Qed.
Hypothesis Demand:windows choices inputs (EventReplayConsumed.conditions choices).
Hypothesis Status:previous_bits choices inputs.
Hypothesis Used:RFJointReadWitness.used choices inputs.
Let E:windows choices inputs (events choices):=
 EventReplayClients.combined _ _ (proj1 (EventReplayConsumed.equivalent _ _) Demand).
Let Needs:=RFJointReadWitness.sufficient choices inputs result Run Along Used.
Let Prior:=RFJointGuardRead.marker choices inputs.
Let Aligned:=RFJointActiveRows.narrow choices inputs (privilege choices inputs result Run Along E Needs Status).
Theorem row30:
 lo_assert_backend_wbu_checker_checker_assert_57_30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result).
Proof.
 exact (RFJointLaneDelegation.row30 choices inputs result RFJointGuardRead.active_only Run Along Needs E Prior Aligned).
Qed.
Hypothesis PC:RFJointGuardTraps.checks choices inputs.
Theorem individual b:
 CheckerRows.CheckerRows.property (RFJointGuardLedger.line b) choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result)
 <-> RFJointGuardEffective.scope b choices inputs result.
Proof.
 refine (iff_trans (RFJointLaneTraps.reduce choices inputs result RFJointGuardRead.active_only
   Run Along Needs E Prior Aligned PC b) _).
 exact (iff_trans (RFJointGuardMaskLast.equivalent _ _ _ _)
   (RFJointGuardEffective.exact_scope _ _ _ _)).
Qed.
Theorem row33:
 lo_assert_backend_wbu_checker_checker_assert_54_33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result)
 <-> RFJointGuardEffective.scope false choices inputs result.
Proof. exact (individual false). Qed.
Theorem row37:
 lo_assert_backend_wbu_checker_checker_assert_50_37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result)
 <-> RFJointGuardEffective.scope true choices inputs result.
Proof. exact (individual true). Qed.
End Link.
End RFJointLaneUse.
Definition guard_lane_audit:=(@RFJointGuardRead.marker,@RFJointGuardRead.source,
 @RFJointReadSwitch.step,@RFJointLaneDelegation.row30,@RFJointLaneTraps.joint,
 @RFJointActiveRows.joint,@RFJointLaneMode.mode,@RFJointLaneUse.joint,
 @RFJointReadWitness.single,@RFJointReadWitness.sufficient,@RFJointLaneUse.observations,@RFJointLaneUse.demanded_events,
 @RFJointGuardEffective.sources,@RFJointGuardEffective.one,@RFJointGuardEffective.replay,@RFJointGuardEffective.exact_scope,@RFJointLaneUse.sources,
 @RFJointLaneUse.necessary,@RFJointLaneUse.row30,@RFJointLaneUse.row33,@RFJointLaneUse.row37).
Print Assumptions guard_lane_audit.
