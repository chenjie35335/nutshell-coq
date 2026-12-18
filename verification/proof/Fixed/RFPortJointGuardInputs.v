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
From NutFixed Require Import RFPortJointModeClose RFPortJointGuardLane RFPortJointGuardTraps
 RFPortJointEffects RFPortJointActive RFPortJointWindow RFPortObservation RFPortReference RFPortRun RFPortProduct
 RFPortTypes RFPortAssertions CheckerRoutes CSRPortLegalBits CSRPortPlainWalk CSRPortOpcode CSRPortTransactionSlim
 CSRPortLog EventReplayConsumed.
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

From NutFixed Require Import FixedCSRAllowed CSRPortActivity CSRPortInvalidForms CSRPortDeniedGuard
 CSRPortSyncMiss CSRPortSyncTrap EventPortSources.
From NutFixed Require Import RFPortLocalStep RFPortCommit RFPortJointJumpBase RFPortIMC.
Module RFJointTrapDifference.
Import RFJointGuardTraps ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortPCPulse.CSRPortPCPulse
 CSRPortData.CSRPortData RFJointGuardLedger RFJointGuardSwitch RFJointIRQOperands.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Local Notation ctrl:=CSRPortSyncControl.CSRPortSyncControl.control.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Local Notation reset:=CSRPortTrapLogic.CSRPortTrapLogic.reset.
Local Notation strobe:=CSRPortIRQRoute.CSRPortIRQRoute.strobe.
Local Notation update:=RFJointIRQLedger.update_bit.
Local Notation pc:=RFJointGuardEffective.pc.
Local Notation closed:=CSRPortInvalidForms.CSRPortInvalidForms.disabled.
Local Notation trap:=CSRPortGuardPolicy.CSRPortGuardPolicy.Trap.
Definition machine b x:=~~b && ~~active x 77999%num.
Definition fault y:=active y 11610%num && active y 19315%num.
Definition action b x y:=
 reset x=false /\
 issued b x=(if machine b x then Some (trap (pc x)) else None) /\
 reported b y=(if machine b x then Some (trap (Store.acc 19147%num y)) else None).
Lemma issued_off b x:is_zero (Store.acc 79019%num x)=true ->strobe x 10 (address b)=false.
Proof.
 move=> Off. rewrite /strobe (CSRPortActivity.CSRPortActivity.disabled _ _ Off). reflexivity.
Qed.
Lemma block {choices p0 old i0 s0 p2 prev i2 s2}
 (v:edge_view choices p0 old i0 s0) (u:edge_view choices p2 prev i2 s2)
 (Ev:LoFormalCircuit.LoFormalCircuit.eval_module choices p0 1 [::lo_module_0] 0%num [::] old i0 false=Some s0)
 accept w past b:
 let x:=lane_store v in let y:=lane_store u in
 RFJointIRQOrigin.decoded accept y w x past ->
 reset x=false ->active y 11610%num=true ->active y 19315%num=true ->
 strobe x 10 (address b)=false /\closed y.
Proof.
 move=> x y [Inactive Enabled] Warm Live Fault.
 have SV:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 case:(CSRPortPlainIdle.CSRPortPlainIdle.classify y)=>[Off|[f Fetch]].
 - have Idle:=Inactive Off. have Block:=CSRPortSyncEvents.CSRPortSyncEvents.unrelated _ Off.
   case:Idle=>[Bad|Quiet];first by rewrite /reset Bad in Warm.
   case:Block=>[Bad|Closed];first by rewrite Bad in Live.
   exact (conj (issued_off _ _ Quiet) Closed).
 have [Packet [Frame [Aligned [Priv Allowed]]]]:=Enabled f Fetch.
 have Bad:FixedCSRAllowed.FixedCSRAllowed.invalid y (CSRPortLegalBits.CSRPortLegalBits.mapped f)=true.
 { case E:(FixedCSRAllowed.FixedCSRAllowed.invalid y (CSRPortLegalBits.CSRPortLegalBits.mapped f));first reflexivity.
   have Clear:=CSRPortFaultCommitted.CSRPortFaultCommitted.regular SU f Fetch E.
   change (active y 19315%num=false) in Clear. by rewrite Clear in Fault. }
 have Closed:=CSRPortInvalidForms.CSRPortInvalidForms.actual SU f (proj2 Fetch) Bad.
 split;last exact Closed.
 case:(CSRPortSyncCells.CSRPortSyncCells.decide y)=>[Sel|Outside].
 - case Deny:(CSRPortLegalBits.CSRPortLegalBits.denied y).
   + have Width:=proj1 (proj2 (proj2 (proj2 (proj2 Frame)))).
     have [Quiet _]:=CSRPortSoftware.CSRPortSoftware.denied_inputs SV SU f (RFJointIRQStep.actions v Ev)
        Fetch (proj1 Aligned) Width Priv Deny.
     exact (issued_off _ _ Quiet).
   have Good:=CSRPortSyncControl.CSRPortSyncControl.legal y f Sel (proj1 (proj2 Aligned)) Deny.
   by rewrite Good in Bad.
 have Skip:CSRPortSyncMiss.CSRPortSyncMiss.outside y.
 { move=> n In. case E:(CSRPortWritePolicy.CSRPortWritePolicy.hit y n);last reflexivity.
   exfalso. apply Outside. exists n. exact (conj In E). }
 exact (CSRPortSyncMiss.CSRPortSyncMiss.suppress x y 10 (address b) Aligned Skip
    ltac:(destruct b;vm_compute;repeat split;reflexivity)
    ltac:(destruct b;unfold CSRPortSyncMiss.CSRPortSyncMiss.addresses,address;cbn [List.In];repeat first [left;reflexivity|right])).
Qed.
Lemma fault_action b x y:reset x=false ->active y 11610%num=true ->active y 19315%num=true ->
 active x 77895%num=true ->active x 77999%num=active y 19152%num ->
 EventPortSources.EventPortSources.destination y ->strobe x 10 (address b)=false ->closed y ->action b x y.
Proof.
 move=> Warm Live Fault Active Sel Width Strobe Disabled.
 split;first exact Warm. split.
 - rewrite RFJointGuardEffective.raw Warm /RFJointGuardEffective.trap_priority Active andbT Strobe. reflexivity.
 - destruct b.
   + exact (CSRPortDeniedGuard.CSRPortDeniedGuard.mtvec _ Disabled).
   change (CSRPortGuardIntent.Instructions.mepc_reference y=
      (if machine false x then Some (trap (Store.acc 19147%num y)) else None)).
   rewrite (CSRPortDeniedGuard.CSRPortDeniedGuard.mepc _ Disabled)
    /CSRPortDeniedGuard.CSRPortDeniedGuard.mepc_rest /CSRPortGuardPolicy.CSRPortGuardPolicy.branch Live Fault /machine Sel.
   unfold EventPortSources.EventPortSources.destination in Width.
   unfold active. case E:(is_zero (Store.acc 19152%num y)) in Width |- *.
   + have [A [B D]]:=Width. rewrite A B D. reflexivity.
   + have [A _]:=Width. rewrite A. reflexivity.
Qed.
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

Definition window x y:=if fault y then
  reset x=false /\ active x 77895%num=true /\ active x 77999%num=active y 19152%num /\
  EventPortSources.EventPortSources.destination y else ctrl x y.
Lemma control:windows choices inputs (fun _ _ _ _ _ x y=>window x y).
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
 have SV:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 change (active x 77895%num=(active y 11610%num && active y 19315%num)) in Active.
 change (window x y). rewrite /window.
 case Live:(fault y).
 - have /andP[On Raised]:=Live.
   have Same:=destination SV SU Align (NoIRQ On) On (Mode On) (D On Raised).
   have Sel:=Logic.eq_trans Same (CSRPortEventSignal.CSRPortEventSignal.delegated y (XL On Raised)).
   have Actual:active x 77895%num=true by rewrite Active On Raised.
   exact (conj (Warm On) (conj Actual (conj Sel (XL On Raised)))).
 split.
 - left. split;first exact (Logic.eq_trans Active Live).
   move=> On. unfold fault in Live. by rewrite On in Live.
 move=> f Fetch Allowed.
 have Good:active y 19315%num=false:=CSRPortFaultCommitted.CSRPortFaultCommitted.regular SU f Fetch Allowed.
 split;first by rewrite Active Good andbF. exact (fun _=>Good).
Qed.
(* On an old discrepancy there are only two possible bits. Reconstruct
   the old reference input as the complement of the recorded core bit. *)
Definition still b i x y past:=
 let old:=bit i (core b past) in
 update (dport b i x) old != update (pulse (checked_bit b i) (reported b y)) (~~old).
Definition advance b i x y past (prior:bool):=
 if fault y then if machine b x then bit i (pc x)!=bit i (Store.acc 19147%num y) else prior
 else if prior then still b i x y past else false.
Fixpoint mismatch b i (ss:seq Store.t):bool:=
 if ss is y::tail then
  if tail is w::x::past then advance b i x y past (mismatch b i tail) else false
 else false.
Lemma vec i ss:mismatch true i ss=false.
Proof.
 elim:ss=>[|y tail IH];first reflexivity.
 destruct tail as [|w [|x past]];try reflexivity.
 change (advance true i x y past (mismatch true i (w::x::past))=false).
 rewrite /advance IH. case:(fault y);reflexivity.
Qed.
Lemma old_value (a b:bool):a<>b ->b= ~~a.
Proof. case:a;case:b;cbn;congruence. Qed.
Lemma normal_edge b i y w x past:i<64 ->active w 10444%num=false ->
 (covered b i (y::w::x::past) <->
   update (dport b i x) (bit i (core b past))=
   update (pulse (checked_bit b i) (reported b y)) (bit i (visible b (w::x::past)))).
Proof.
 move=> N Warm.
 change (bit i (execute b x (core b past))=bit i (report b y (retire b w (spec b (x::past)))) <->
   update (dport b i x) (bit i (core b past))=
   update (pulse (checked_bit b i) (reported b y)) (bit i (visible b (w::x::past)))).
 rewrite /bit /execute /visible /report /retire Warm (from_spec b _ _ _ N) /dport.
 case:(reset x).
 - rewrite reset_zero. reflexivity.
 rewrite (from_dut b _ _ _ N). reflexivity.
Qed.
Lemma unchanged b i x y:action b x y ->
 forall a c,update (dport b i x) a=update (pulse (checked_bit b i) (reported b y)) c <->
 if machine b x then bit i (pc x)=bit i (Store.acc 19147%num y) else a=c.
Proof.
 move=> [Reset [Issue Report]] a c.
 rewrite /dport Reset Issue Report. case:(machine b x);reflexivity.
Qed.
Lemma none_diff (a b:bool):(a!=b)=false <-> a=b.
Proof. by case:a;case:b;split=>//;discriminate. Qed.
Import RFPortJointWindow.
Lemma track b i start:ProtocolRun.initial_run choices inputs start ->
 i<64 ->i<>offset b ->
 forall stores xs final rest,RFObservation.logged choices start xs final stores ->
 samples inputs=xs++rest ->(mismatch b i stores=false <->covered b i stores).
Proof.
 move=> Init N Other. elim=>[|y stores IH] xs final rest Log At;first (split;move=>_;reflexivity).
 destruct stores as [|w [|x past]].
 - split;first exact (fun _=>cold Init _ _ _ _ _ Log Logic.eq_refl). move=>_. reflexivity.
 - split;first exact (fun _=>cold Init _ _ _ _ _ Log Logic.eq_refl). move=>_. reflexivity.
 have [p [prev [a [u [Before [_ [Y _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Split:samples inputs=p++a::rest by rewrite At Y cat_rcons.
 have Prior:=IH p prev (a::rest) Before Split.
 have Decode:=RFJointEventUses.actual choices inputs result accept Run Along Events Earlier Modes
    _ _ _ _ _ _ _ _ Init At Log.
 have Warm:=RFJointIRQPrior.warm Run At Log.
 have Gate:if fault y then action b x y else ctrl x y.
 { have [pre [s [r [s0 [m [s1 [k [v [wv [uv [X [W [U [Seq [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
      RFJointThree.window _ _ _ _ _ _ _ _ _ _ At Log.
   subst x w y. have G:=control _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu.
   unfold window in G. case H:(fault (lane_store uv)) in G |- *;last exact G.
   have /andP[On Raised]:=H. have [Rst [Taken [Sel XL]]]:=G.
   have [Idle Quiet]:=block v uv Ev _ _ _ b Decode Rst On Raised.
   exact (fault_action _ _ _ Rst On Raised Taken Sel XL Idle Quiet). }
 change (advance b i x y past (mismatch b i (w::x::past))=false <->covered b i (y::w::x::past)).
 rewrite /advance. case Trap:(fault y) in Gate |- *.
 - rewrite (normal_edge _ _ _ _ _ _ N Warm) (unchanged _ _ _ _ Gate).
   case:(machine b x);first exact (none_diff _ _). exact Prior.
 case Prev:(mismatch b i (w::x::past)).
 - have D:bit i (core b past)<>bit i (visible b (w::x::past)).
   { move=> EQ. have Contra:=proj2 Prior EQ. by rewrite Prev in Contra. }
   rewrite (normal_edge _ _ _ _ _ _ N Warm) (old_value _ _ D). exact (none_diff _ _).
 split;last (move=>_;reflexivity). move=> _.
 exact (RFJointReadSwitch.step Run Init At Log Demand _ b i N Other Decode Gate (proj1 Prior Prev)).
Qed.
Definition escaped b:=forall start stores state,ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 CheckerRows.CheckerRows.enabled (line b) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state ->
 forall i,i<64 ->i<>offset b ->mismatch b i stores=false.
Theorem exact b:
 CheckerRows.CheckerRows.property (line b) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result)
 <->RFJointGuardEffective.scope b choices inputs result /\escaped b.
Proof.
 have Mask:=iff_trans (RFJointGuardMaskLast.equivalent b choices inputs result)
      (RFJointGuardEffective.exact_scope b choices inputs result).
 refine (iff_trans (run_iff b _ _ _ Run) _).
 split.
 - move=> Rows. split.
   + apply (proj1 Mask). move=> start stores state Init Log Root On.
     exact (necessary b stores (Rows start stores state Init Log Root On)).
   move=> start stores state Init Log Root On i N Other.
   apply (proj2 (track b i start Init N Other _ _ _ [::] Log (Logic.eq_sym (cats0 _)))).
   have Eq:=proj1 (whole b stores) (Rows start stores state Init Log Root On).
   by rewrite /covered Eq.
 move=> [A B] start stores state Init Log Root On i N.
 apply (proj1 (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _)).
 case:(boolP (i==offset b))=>[/eqP ->|Other].
 - have Last:=proj2 (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _)
     (proj2 Mask A start stores state Init Log Root On).
   rewrite Last. elim:(samples_at_output stores)=>[|entry tail IH];first reflexivity.
   cbn [LatestVisibleWrite.latest]. by rewrite raw_reference IH.
 rewrite -(dut_bit _ _ _ N) -(ref_output _ _ _ N).
 have Diff:i<>offset b:=fun E=>negP Other (introT eqP E).
 exact (proj1 (track b i start Init N Diff _ _ _ [::] Log (Logic.eq_sym (cats0 _)))
  (B start stores state Init Log Root On i N Diff)).
Qed.
End Reduction.
End RFJointTrapDifference.

Module RFJointGuardInputs.
Import ReferenceLayout ReferenceTypes RFObservation ActualFlatEdgeView ActualRegisterLane
 CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortOpcode.CSRPortOpcode RFJointReadWitness.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition same e u w past:=
 RFJointEffects.physical e (w::past)=RFJointEffects.current e u (w::past).
Lemma latest choices inputs result start u w past e:
 generated_lo_run choices inputs=Some result ->ProtocolRun.initial_run choices inputs start ->
 logged choices start (samples inputs) (C.final_state result) (u::w::past) ->
 List.In e lanes ->RFJointActive.valid u ->
 (checked e choices inputs result <->same e u w past).
Proof.
 move=> Run Init Log Member Live.
 have [st [Root Enabled]]:=RFJointGuardEarlier.current _ _ _ _ _ _ _ _ Run Log Member Live.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have Last:=view_root uv. rewrite Root in Last.
 have Ended:u=C.current_values st by rewrite U /lane_store (Some_inj Last).
 clear U. subst u.
 refine (iff_trans (RFJointEffects.equivalent e _ _ _ Member Run) _). split.
 - move=> Ready. exact (Ready _ _ Root (ex_intro _ start (conj Init Log)) Enabled).
 - move=> Steady state stores At [initial [Old D]] On.
   rewrite Root in At. have Same:=Some_inj At. subst state.
   unfold ProtocolRun.initial_run in Init,Old.
   have SameStart:=Some_inj (Logic.eq_trans (Logic.eq_sym Init) Old). subst initial.
   have SameLog:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ Log D. subst stores.
   exact Steady.
Qed.
Fixpoint recent e (stores:seq Store.t):Prop:=match stores with
 |[::]=>True
 |u::rest=>if is_zero (Store.acc 11610%num u) then recent e rest
           else match rest with [::]=>True |w::past=>same e u w past end
 end.
Lemma focus e u w past stores:latest_row u w past stores ->
 recent e stores ->RFJointActive.valid u /\ same e u w past.
Proof.
 move=> Trace. induction Trace as [Live|a rest Gap Old IH].
 - cbn [recent]. rewrite /RFJointActive.valid in Live. rewrite Live. exact (conj Live).
 - cbn [recent]. rewrite Gap. exact IH.
Qed.
Lemma supplied choices inputs start e stores:List.In e lanes ->
 recent e stores ->seen choices inputs start e stores.
Proof.
 move=> Member Ok u w past small ret j rest Old Run Along Cut Init Log.
 have [Live Agree]:=focus _ _ _ _ _ Old Ok.
 exact (proj2 (latest _ _ _ _ _ _ _ _ Run Init Log Member Live) Agree).
Qed.
Section Proof.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Lemma previous e start xs final stores:
 List.In e lanes ->ProtocolRun.initial_run choices inputs start ->
 logged choices start xs final stores ->
 forall j rest,samples inputs=cat xs (j::rest) ->seen choices inputs start e stores ->
 recent e stores.
Proof.
 move=> Member Init Log. induction Log as [|prefix prev past i cur st Tail IH Eval Root].
 - move=> j rest Cut Need. exact Logic.I.
 move=> j rest Cut Need. cbn [recent].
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
 exact (proj1 (latest _ _ _ _ _ _ _ _ Short Base Project Member Off)
   (Need _ _ _ _ _ _ _ (observe _ _ _ Off) Short Legal Split Base Project)).
Qed.
Definition picked y:=RFJointGuardRead.selected y \/ exists m,RFJointSavedCommand.source m y.
Definition operand y past:=forall e,List.In e lanes ->index e=to_nat (Store.acc 26367%num y) ->recent e past.
Definition required:=forall start xs final rest y w x past f,
 ProtocolRun.initial_run choices inputs start ->samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::w::x::past) ->
 CSRPortTransactionSlim.CSRPortTransactionSlim.fetched f y ->
 CSRPortLegalBits.CSRPortLegalBits.denied y=false ->picked y ->
 match f with RW|RS|RC=>operand y (w::x::past) |_=>True end.
Theorem exact_inputs:required <->used choices inputs /\ RFJointSavedCommand.used choices inputs.
Proof.
 split.
 - move=> Need.
   have Feed:forall y w x past start,operand y (w::x::past) ->consumed choices inputs y w x past start.
   { move=> y w x past start Data e Mem Idx. exact (supplied _ _ _ _ _ Mem (Data _ Mem Idx)). }
   split.
   + move=> start xs final rest y w x past f Init Cut Log Fetch Pass Addr.
     have Old:=Need _ _ _ _ _ _ _ _ _ Init Cut Log Fetch Pass (or_introl Addr).
     destruct f;try exact Logic.I;exact (Feed _ _ _ _ _ Old).
   + move=> start xs final rest y w x past f m Init Cut Log Fetch Pass Addr.
     have Old:=Need _ _ _ _ _ _ _ _ _ Init Cut Log Fetch Pass (or_intror (ex_intro _ m Addr)).
     destruct f;try exact Logic.I;exact (Feed _ _ _ _ _ Old).
 - move=> [Read Saved] start xs final rest y w x past f Init Cut Log Fetch Pass Addr.
   have [p [s [i [v [Old [_ [Eq _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
   have Earlier:samples inputs=cat p (i::rest) by rewrite Cut Eq cat_rcons.
   have Bank:consumed choices inputs y w x past start ->operand y (w::x::past).
   { move=> Need e Member Idx. exact (previous _ _ _ _ _ Member Init Old _ _ Earlier (Need _ Member Idx)). }
   case:Addr=>[Guard|[m Field]].
   + have Seen:=Read _ _ _ _ _ _ _ _ _ Init Cut Log Fetch Pass Guard.
     destruct f;try exact Logic.I;exact (Bank Seen).
   + have Seen:=Saved _ _ _ _ _ _ _ _ _ m Init Cut Log Fetch Pass Field.
     destruct f;try exact Logic.I;exact (Bank Seen).
Qed.
Hypothesis Event:CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (EventReplayConsumed.conditions choices).
Hypothesis Need:required.
Let Read:=proj1 (proj1 exact_inputs Need).
Let Saved:=proj2 (proj1 exact_inputs Need).
Theorem mode:RFJointGuardEarlier.modes choices inputs.
Proof. exact (RFJointSavedWalk.mode _ _ _ Run Along Event Read Saved). Qed.
Theorem row30:
 lo_assert_backend_wbu_checker_checker_assert_57_30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result).
Proof. exact (RFJointSavedWalk.row30 _ _ _ Run Along Event Read Saved). Qed.
Let Events:=EventReplayClients.combined _ _ (proj1 (EventReplayConsumed.equivalent _ _) Event).
Let Demand:=RFJointReadWitness.sufficient choices inputs result Run Along Read.
Let Prior:=RFJointGuardRead.marker choices inputs.
Let Aligned:=RFJointActiveRows.narrow choices inputs mode.
Theorem row33:
 lo_assert_backend_wbu_checker_checker_assert_54_33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result)
 <-> RFJointGuardEffective.scope false choices inputs result /\ RFJointTrapDifference.escaped choices inputs result false.
Proof.
 exact (RFJointTrapDifference.exact choices inputs result RFJointGuardRead.active_only Run Along Demand Events Prior Aligned false).
Qed.
Theorem row37:
 lo_assert_backend_wbu_checker_checker_assert_50_37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result)
 <-> RFJointGuardEffective.scope true choices inputs result.
Proof.
 refine (iff_trans (RFJointTrapDifference.exact choices inputs result RFJointGuardRead.active_only
    Run Along Demand Events Prior Aligned true) _).
 split;first exact (@proj1 _ _).
 move=> H. split;first exact H.
 move=> start stores state Init Log Root On i N Other.
 exact (RFJointTrapDifference.vec i stores).
Qed.
End Proof.
End RFJointGuardInputs.
From NutFixed Require Import RFPortJointLaneHistory RFPortJointUnitRange.
Module RFJointStrictPrefix.
Import ReferenceLayout ReferenceTypes RFObservation ActualFlatEdgeView ActualRegisterLane
 CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples RFAssertions
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone RFJointReadWitness.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation produced:=RFJointEffects.computed.
Local Notation expected:=RFJointEffects.compute.
Local Notation recipes:=RFJointEffects.book.
Local Notation physical:=RFJointEffects.physical.
Local Notation current:=RFJointEffects.current.
Local Notation selected:=RFLocalStep.selected.
Local Notation wrote:=RFLocalStep.wrote.
Local Notation valid:=RFJointActive.valid.
Local Notation fired:=RFJointActive.fired.
Local Notation ordinary:=RFJointJumpBase.effects.
Definition old e w past:=if is_zero (Store.acc 8544%num w) then physical e past else zeros 64.
(* This is the fallback for unmatched operand, destination or owner
   histories. A single write is invisible when it reproduces the old
   value. No ordinary verified instruction requires an extra equality. *)
Definition difference e u w past value:Prop:=
 match selected e u,wrote (index e) w with
 |None,false=>True
 |None,true=>value=old e w past
 |Some k,false=>old e w past=expected recipes k u
 |Some k,true=>value=expected recipes k u
 end.
Definition requests choices inputs:=forall start xs final rest u w x older,
 ProtocolRun.initial_run choices inputs start ->samples inputs=xs++rest ->
 logged choices start xs final (u::w::x::older) ->
 valid u ->fired x ->RFCommit.owner (x::older)=Some x ->
 Store.acc 75994%num x=[::true] ->
 forall e,List.In e lanes ->
 ordinary e u w (x::older) \/ difference e u w (x::older) (produced x).
Definition settled e u past:=physical e past=current e u past.
Lemma advance e u w past:settled e w past ->
 (settled e u (w::past) <->difference e u w past (RFJointEffects.captured past)).
Proof.
 move=> Prior.
 have Left:physical e (w::past)=
   if wrote (index e) w then RFJointEffects.captured past else old e w past.
 { cbn [RFJointEffects.physical]. rewrite /wrote /old.
   case:(is_zero (Store.acc 8544%num w));last reflexivity.
   case:(is_zero (Store.acc 8429%num w));first reflexivity. reflexivity. }
 have Right:current e u (w::past)=
   if selected e u is Some k then expected recipes k u else old e w past.
 { rewrite /current /RFJointReadOrigin.take_now /RFJointReadOrigin.event.
   case:(selected e u)=>[k|];first reflexivity.
   cbn [RFJointReadOrigin.newest]. rewrite /old.
   case:(is_zero (Store.acc 8544%num w));last reflexivity. exact (Logic.eq_sym Prior). }
 rewrite /settled Left Right /difference.
 case:(selected e u)=>[k|];case:(wrote (index e) w);try reflexivity.
 split;first exact (fun _=>Logic.I). move=>_. reflexivity.
Qed.
Lemma standard e choices start init xs final u w past:
 List.In e lanes ->
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (u::w::past) ->ordinary e u w past ->settled e u (w::past).
Proof.
 move=> Member Init Log Ok.
 have [p [prev [j [v [Tail [U _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [st [Root [_ Ref]]]:=RFJointReadOrigin.state e _ _ _ Member Init _ _ _ Log.
 have Eq:=view_root v. rewrite Root in Eq. have Same:=Some_inj Eq. subst st.
 subst u. have Result:=RFJointJumpBase.valid _ _ _ _ e _ _ _ _ _ v Tail Ok.
 have D:=RFJointWriteOrigin.history _ _ _ _ _ e Tail.
 have B:=RFJointUnitRange.history _ _ _ _ _ _ e Init Tail.
 have P:=RFJointEffects.latest_issue _ _ _ _ _ _ e Init Tail.
 have A:=RFJointEffects.step e _ _ _ _ _ v _ (RFJointEffects.previous e _ _ _ _ _ Tail).
 exact (Logic.eq_trans (Logic.eq_sym P) (Logic.eq_trans (Logic.eq_sym B)
    (Logic.eq_trans (Logic.eq_sym D) (Logic.eq_trans (Logic.eq_sym Result) (Logic.eq_trans Ref A))))).
Qed.
Definition tested choices inputs:=forall start xs final rest u w past,
 ProtocolRun.initial_run choices inputs start ->samples inputs=xs++rest ->
 logged choices start xs final (u::w::past) ->valid u ->
 forall e,List.In e lanes ->settled e u (w::past).
Definition family choices inputs:=forall small ret rest,
 generated_lo_run choices small=Some ret ->lo_assumptions_along choices small ->
 samples inputs=cat (samples small) rest ->
 (forall base,ProtocolRun.initial_run choices small base <->ProtocolRun.initial_run choices inputs base) ->
 RFIMC.nonzero_gprs choices small ret.
Section Proof.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Lemma propagate:requests choices inputs \/ tested choices inputs ->
 forall start xs final stores,ProtocolRun.initial_run choices inputs start ->
 logged choices start xs final stores ->forall rest,samples inputs=xs++rest ->
 forall e,List.In e lanes ->forall u past,stores=u::past ->settled e u past.
Proof.
 move=> Source start xs final stores Init Log.
 induction Log as [|prefix prev prior j next st Tail IH Eval Root]=>rest Cut e Member u past Eq;first discriminate Eq.
 injection Eq as E1 E2. subst u past.
 pose y:=C.current_values st.
 have Whole:logged choices start (rcons prefix j) next (y::prior):=
   RFObservation.append _ _ _ _ _ _ _ _ Tail Eval Root.
 have Local:RFJointActive.current (fun e y w past=>settled e y (w::past)) e y prior.
 { destruct prior as [|w [|x older]];try exact Logic.I.
   move=> Live Fire Owner EX. right.
   case:Source=>[Ready|Prior].
   - case:(Ready _ _ _ _ _ _ _ _ Init Cut Whole Live Fire Owner EX e Member)=>[Good|Patch].
     + exact (standard _ _ _ _ _ _ _ _ _ Member Init Whole Good).
     have Old:=IH (j::rest) ltac:(by rewrite Cut cat_rcons) e Member w (x::older) Logic.eq_refl.
     apply (proj2 (advance _ _ _ _ Old)). rewrite /RFJointEffects.captured Owner. exact Patch.
   exact (Prior _ _ _ _ _ _ _ Init Cut Whole Live e Member). }
 have Step:=RFJointActive.step _ _ _ _ _ _ _ _ _ Init Whole Local.
 destruct prior as [|w older].
 - change (selected e y=None) in Step.
   change (physical e [::]=current e y [::]).
   rewrite /current /RFJointReadOrigin.take_now /RFJointReadOrigin.event Step. reflexivity.
 case:Step=>[[NoneNow Missing]|Done];last exact Done.
 have Old:=IH (j::rest) ltac:(by rewrite Cut cat_rcons) e Member w older Logic.eq_refl.
 apply (proj2 (advance _ _ _ _ Old)). rewrite /difference NoneNow Missing. exact Logic.I.
Qed.
Lemma local_iff:requests choices inputs <->tested choices inputs.
Proof.
 split.
 - move=> Req start xs final rest u w past Init Cut Log Live e Member.
   exact (propagate (or_introl Req) _ _ _ _ Init Log _ Cut e Member _ _ Logic.eq_refl).
 move=> T start xs final rest u w x older Init Cut Log Live Fire Owner EX e Member.
 right. have [p [prev [j [v [Tail [_ [Eq _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Old:=propagate (or_intror T) _ _ _ _ Init Tail (j::rest) ltac:(by rewrite Cut Eq cat_rcons)
  e Member w (x::older) Logic.eq_refl.
 have Delta:=proj1 (advance e u _ _ Old) (T _ _ _ _ _ _ _ Init Cut Log Live e Member).
 rewrite /RFJointEffects.captured Owner in Delta. exact Delta.
Qed.
Local Transparent lanes.
Lemma lane choices0 inputs0 result0 e: RFIMC.nonzero_gprs choices0 inputs0 result0 ->List.In e lanes ->
 property (target (path e)) choices0 (R.observation_phase inputs0) (C.final_state result0).
Proof.
 move=> G In.
 have All:List.Forall (fun e=>property (target (path e)) choices0 (R.observation_phase inputs0) (C.final_state result0)) lanes.
 { unfold RFIMC.nonzero_gprs in G.
   move:G=> [H31 [H30 [H29 [H28 [H27 [H26 [H25 [H24 [H23 [H22 [H21 [H20 [H19 [H18 [H17 [H16 [H15 [H14 [H13 [H12 [H11 [H10 [H9 [H8 [H7 [H6 [H5 [H4 [H3 [H2 H1]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].

   constructor;first exact H1.
   constructor;first exact H2.
   constructor;first exact H3.
   constructor;first exact H4.
   constructor;first exact H5.
   constructor;first exact H6.
   constructor;first exact H7.
   constructor;first exact H8.
   constructor;first exact H9.
   constructor;first exact H10.
   constructor;first exact H11.
   constructor;first exact H12.
   constructor;first exact H13.
   constructor;first exact H14.
   constructor;first exact H15.
   constructor;first exact H16.
   constructor;first exact H17.
   constructor;first exact H18.
   constructor;first exact H19.
   constructor;first exact H20.
   constructor;first exact H21.
   constructor;first exact H22.
   constructor;first exact H23.
   constructor;first exact H24.
   constructor;first exact H25.
   constructor;first exact H26.
   constructor;first exact H27.
   constructor;first exact H28.
   constructor;first exact H29.
   constructor;first exact H30.
   constructor;first exact H31.
   constructor. }
 exact (proj1 (List.Forall_forall _ _) All e In).
Qed.
Lemma pack small ret:(forall e,List.In e lanes ->checked e choices small ret) ->
 RFIMC.nonzero_gprs choices small ret.
Proof.
 move=> H. unfold RFIMC.nonzero_gprs.
 split;first exact (H _ member_31).
 split;first exact (H _ member_30).
 split;first exact (H _ member_29).
 split;first exact (H _ member_28).
 split;first exact (H _ member_27).
 split;first exact (H _ member_26).
 split;first exact (H _ member_25).
 split;first exact (H _ member_24).
 split;first exact (H _ member_23).
 split;first exact (H _ member_22).
 split;first exact (H _ member_21).
 split;first exact (H _ member_20).
 split;first exact (H _ member_19).
 split;first exact (H _ member_18).
 split;first exact (H _ member_17).
 split;first exact (H _ member_16).
 split;first exact (H _ member_15).
 split;first exact (H _ member_14).
 split;first exact (H _ member_13).
 split;first exact (H _ member_12).
 split;first exact (H _ member_11).
 split;first exact (H _ member_10).
 split;first exact (H _ member_9).
 split;first exact (H _ member_8).
 split;first exact (H _ member_7).
 split;first exact (H _ member_6).
 split;first exact (H _ member_5).
 split;first exact (H _ member_4).
 split;first exact (H _ member_3).
 split;first exact (H _ member_2).
 exact (H _ member_1).
Qed.
Local Opaque lanes.
Lemma to_test:family choices inputs ->tested choices inputs.
Proof.
 move=> Full start xs final rest u w past Init Cut Log Live e Member.
 have [p [prev [j [v [Tail [_ [Eq _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have NE:xs<>[::].
 { move=> Zero. have Len:=f_equal (@size C.sample) Eq. by rewrite Zero size_rcons in Len. }
 have [small [ret [Tiny [Legal [Split First]]]]]:=RFJointTrapCut.prefix _ _ _ _ _ Run Along Cut NE.
 have Base:=proj2 (First start) Init.
 have Project:=RFJointTrapPC.replay _ _ _ _ _ _ _ Tiny Split Base Log.
 have Bound:samples inputs=cat (samples small) rest by rewrite Split.
 exact (proj1 (RFJointGuardInputs.latest _ _ _ _ _ _ _ _ Tiny Base Project Member Live)
   (lane _ _ _ _ (Full _ _ _ Tiny Legal Bound First) Member)).
Qed.
Lemma empty small ret start state:
 generated_lo_run choices small=Some ret ->
 logged choices start (samples small) (C.final_state ret) [::] ->
 C.state_at [::] (C.final_state ret)=Some state ->forall e, settled e (C.current_values state) [::].
Proof.
 move=> Tiny Log Root e.
 have Nil:samples small=[::].
 { remember (samples small) as xs. remember [::] as stores eqn:Eq in Log.
   destruct Log;first reflexivity. discriminate Eq. }
 have Count:R.input_count small=0.
 { have W:=f_equal (@size C.sample) Nil. by rewrite /samples size_map size_iota in W. }
 have [st [R0 Off]]:=CSRPortResetRun.CSRPortResetRun.empty_disabled _ _ _ Tiny Count.
 rewrite Root in R0. have Eq:=Some_inj R0. subst st.
 have [st [te Snap]]:=S.observed _ _ _ Tiny. have At:=S.root Snap.
 rewrite Root in At. have Eq:=Some_inj At. subst st.
 rewrite /settled /current /RFJointReadOrigin.take_now /RFJointReadOrigin.event /selected
  (path_value Snap _ _ _ _ EventPortCommit.EventPortCommit.ref_valid) (RFJointEffects.no_enable _ Off).
 reflexivity.
Qed.
Theorem exact_family:family choices inputs <-> requests choices inputs.
Proof.
 split;first exact (fun Full=>proj2 local_iff (to_test Full)).
 move=> Req small ret rest Tiny Legal Cut First. apply pack.
 move=> e Member. apply (proj2 (RFJointEffects.equivalent _ _ _ _ Member Tiny)).
 move=> st stores Root [start [Init Log]] Enabled.
 destruct stores as [|u past];first exact (empty _ _ _ _ Tiny Log Root e).
 have [p [prev [j [v [Tail [U _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have At:=view_root v. rewrite Root in At.
 have Same:u=C.current_values st by rewrite U /lane_store (Some_inj At).
 clear U. subst u.
 exact (propagate (or_introl Req) _ _ _ _ (proj1 (First start) Init) Log _ Cut e Member _ _ Logic.eq_refl).
Qed.
Lemma prior:family choices inputs ->RFJointGuardInputs.required choices inputs.
Proof.
 move=> Full. apply (proj2 (RFJointGuardInputs.exact_inputs choices inputs result Run Along)).
 have Supplied:forall start y w x past,ProtocolRun.initial_run choices inputs start ->
   consumed choices inputs y w x past start.
 { move=> start y w x past Init e Mem Index u prev tail small ret j rest Last Tiny Legal Cut Base Log.
   have First:forall base,ProtocolRun.initial_run choices small base <->ProtocolRun.initial_run choices inputs base.
   { move=> base. split=> X.
     - have Q:=Base. unfold ProtocolRun.initial_run in Q,X.
       have E:=Some_inj (Logic.eq_trans (Logic.eq_sym X) Q). subst base. exact Init.
     have Q:=Init. unfold ProtocolRun.initial_run in Q,X.
     have E:=Some_inj (Logic.eq_trans (Logic.eq_sym X) Q). subst base. exact Base. }
   exact (lane _ _ _ _ (Full small ret _ Tiny Legal Cut First) Mem). }
 split.
 - move=> start xs final rest y w x past f Init Cut Log Fetch Pass Addr.
   destruct f;try exact Logic.I;exact (Supplied _ _ _ _ _ Init).
 move=> start xs final rest y w x past f m Init Cut Log Fetch Pass Addr.
 destruct f;try exact Logic.I;exact (Supplied _ _ _ _ _ Init).
Qed.
Local Notation EventScope:= (CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (EventReplayConsumed.conditions choices)).
Local Notation phase:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
(* Safe event consumption is a separate control obligation. In
   particular a zero interrupt number alone does not imply blocked. *)
Hypothesis Event:EventScope.
Theorem mode:requests choices inputs ->RFJointGuardEarlier.modes choices inputs.
Proof.
 move=> Local. exact (RFJointGuardInputs.mode _ _ _ Run Along Event (prior (proj2 exact_family Local))).
Qed.
Theorem combined:
 (family choices inputs /\
 lo_assert_backend_wbu_checker_checker_assert_57_30 choices phase final /\
 lo_assert_backend_wbu_checker_checker_assert_54_33 choices phase final /\
 lo_assert_backend_wbu_checker_checker_assert_50_37 choices phase final)
 <->
 (requests choices inputs /\
 RFJointGuardEffective.scope false choices inputs result /\
 RFJointTrapDifference.escaped choices inputs result false /\
 RFJointGuardEffective.scope true choices inputs result).
Proof.
 split.
 - move=> [Full [_ [E V]]]. have Old:=prior Full.
   have [Bit Esc]:=proj1 (RFJointGuardInputs.row33 _ _ _ Run Along Event Old) E.
   exact (conj (proj1 exact_family Full) (conj Bit (conj Esc
    (proj1 (RFJointGuardInputs.row37 _ _ _ Run Along Event Old) V)))).
 move=> [Local [Bit [Esc V]]]. have Full:=proj2 exact_family Local. have Old:=prior Full.
 exact (conj Full (conj (RFJointGuardInputs.row30 _ _ _ Run Along Event Old)
   (conj (proj2 (RFJointGuardInputs.row33 _ _ _ Run Along Event Old) (conj Bit Esc))
     (proj2 (RFJointGuardInputs.row37 _ _ _ Run Along Event Old) V)))).
Qed.
End Proof.
End RFJointStrictPrefix.

Definition guard_inputs_audit:=(@RFJointGuardInputs.latest,@RFJointGuardInputs.previous,@RFJointGuardInputs.exact_inputs,
 @RFJointTrapDifference.block,@RFJointTrapDifference.fault_action,@RFJointTrapDifference.control,@RFJointTrapDifference.vec,
 @RFJointTrapDifference.track,@RFJointTrapDifference.exact,
 @RFJointGuardInputs.mode,@RFJointGuardInputs.row30,@RFJointGuardInputs.row33,@RFJointGuardInputs.row37,
 @RFJointStrictPrefix.advance,@RFJointStrictPrefix.standard,@RFJointStrictPrefix.propagate,
 @RFJointStrictPrefix.local_iff,@RFJointStrictPrefix.exact_family,
 @RFJointStrictPrefix.mode,@RFJointStrictPrefix.combined).
Print Assumptions guard_inputs_audit.
