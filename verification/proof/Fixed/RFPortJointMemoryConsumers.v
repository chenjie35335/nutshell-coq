From NutFixed Require Import RFPortJointBatch RFPortJointIRQStrict.
(* Source section Synchronized. *)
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
From NutFixed Require Import RFPortJointBus RFPortJointCycle RFPortJointActive.
From NutFixed Require Import RFPortJointWindow RFPortJointPipeCone RFPortJointPipeHistory RFPortJointReady RFPortLoadHistoryFire MemoryQueueOccupancyStep.
From NutFixed Require Import RFPortJointQueueReset RFPortJointLoadPulse MemoryQueueRunHistory.
From NutFixed Require Import RFPortJointLoadLedger RFPortJointReadValid RFPortLoadHistoryBuffered RFPortLoadReference.
From NutFixed Require Import RFPortJointLoadWindow RFPortLoadHistoryRAM RFPortLoadHistoryReport MemoryDataQueueDequeue RFPortJointLoadCredit RFPortJointBalancedLoad RFPortLoadHistoryControl.
From NutFixed Require Import QueueReceiptCore.
From NutFixed Require QueueReceiptReplay.

From NutFixed Require Import CSRPortData CSRPortEventRequests CSRPortEventTrace CSRPortPCResolved CSRPortPCResolvedViews CSRPortPCSourceEndpoint CSRPortPCSourcePrefix CSRPortPhysical CSRPortPlainWalk CSRPortRS1Bank CSRPortResetFacts CSRPortStateBranches CSRPortSyncIdle CSRPortThreeView EventPortCommit EventPortDelay ForwardNodes MemoryDataAddress MemoryDataAddressReference MemoryEventActual MemoryEventWindow MemoryExceptionRunScope MemoryLaneDecode MemoryLaneReference MemoryLaneReports MemoryPayloadAddress MemoryPayloadEndpoint MemoryPayloadFields MemoryPayloadGate MemoryPayloadHeld MemoryPayloadKind MemoryPayloadQueue MemoryWidthCompletion MemoryWidthOwner MemoryWidthPhase MemoryWidthReference MemoryWidthSame PCPortReference QueueReceiptReplay RFPortJointExitProtocol RFPortJointJumpBase RFPortJointMulStages RFPortJointPC RFPortJointReportRows RFPortJointThree ReferenceEventPayload.

From NutFixed Require Import MemoryPayloadBlend MemoryPayloadPhysical MemoryPayloadDestination MemoryPayloadLimited MemoryPayloadSuperpage.
Module RFJointPhysicalPayload.
Import CheckerRows.CheckerRows MemoryPayloadEndpoint RFPortJointReportRows.RFJointReportRows
 MemoryPayloadBlend.
Local Notation bank:=MemoryLaneReports.MemoryLaneReports.bank.
Local Notation key:=MemoryDataAddressReference.MemoryDataAddressReference.decode.
Local Notation switched:=MemoryDataAddressReference.MemoryDataAddressReference.translation.
Local Notation entry:=RFJointDataLeaf.entry.
Local Notation height:=RFJointDataLeaf.height.
Local Notation wires:=RFJointDataLeaf.wires.
Local Notation rowset:=MemoryPayloadAddress.rows.
Local Notation first:=MemoryPayloadAddress.first_hit.
Local Notation operands:=MemoryPayloadAddress.operands.
Local Notation report:=MemoryPayloadAddress.report.
Local Notation physical:=MemoryPayloadPhysical.physical.
Local Notation canonical:=MemoryCanonicalAddress39.canonical.
Definition corresponds a r:=
 [&& key a==decode r, switched a==vm r, off a 14%num==translated r,
     off a 55%num==height (wires r) & off a 157%num==entry (wires r)].
Lemma table load: all (fun a=>has (corresponds a) (bank load)) (rowset load).
Proof. destruct load;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Lemma pair a rs:has (corresponds a) rs -> exists r,List.In r rs /\ corresponds a r.
Proof.
 elim:rs=>[|r rs IH];first by [].
 move/orP=>[H|H];first by exists r;split;[left|].
 have [q [In OK]]:=IH H. exists q. split;first by right. exact OK.
Qed.
Lemma locate xs s a:first xs s=Some a ->List.In a xs.
Proof.
 elim:xs=>[|x xs IH];first discriminate.
 cbn [MemoryPayloadAddress.first_hit].
 case:(is_zero _);first by move=> H;right;apply IH.
 move=> H. left. exact (Some_inj H).
Qed.
Definition condition load a r s:Prop:=
 if RFJointAddressTrip.aligned s r && RFJointDataVM.translating s
 then (if RFJointDataRights.success s load r
    then MemoryPayloadSuperpage.matches (Store.acc (height (wires r)) s) (Store.acc (entry (wires r)) s) (operands a s)
    else report (operands a s)=operands a s)
 else canonical (operands a s).
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma row_iff load a r:List.In a (rowset load) ->
 List.In r (bank load) ->corresponds a r ->
 (MemoryPayloadAddress.comparable a s <->condition load a r s).
Proof.
 move=> A In /andP[_ /andP[/eqP Switch /andP[/eqP Take /andP[/eqP Level /eqP Entry]]]].
 have Member:List.In a (MemoryDataAddressReference.MemoryDataAddressReference.st ++ MemoryDataAddressReference.MemoryDataAddressReference.ld).
 { apply List.in_or_app. destruct load;[by right|by left]. }
 have Align:=N.all_list_member _ _ _ _ (RFJointAddressTrip.checked load) In.
 have Gate:=N.all_list_member _ _ _ _ (RFJointDataVM.table load) In.
 have Leaf:=N.all_list_member _ _ _ _ (RFJointDataLeaf.table load) In.
 have Rights:=N.all_list_member _ _ _ _ (RFJointDataRights.table load) In.
 have [_ Decision]:=RFJointDataVM.gate_value snap r Align Gate.
 have OK:=RFJointDataLeaf.result snap r Leaf.
 have Access:=RFJointDataRights.rights snap load r Gate Rights.
 have Accept:MemoryPayloadDestination.success a s=RFJointDataRights.success s load r.
 { by rewrite -(MemoryPayloadDestination.selected snap a Member) Take OK
     /RFJointDataLeaf.success /RFJointDataRights.success Access. }
 refine (iff_trans (MemoryPayloadDestination.comparable snap a Member) _).
 rewrite /MemoryPayloadDestination.requirement /condition /MemoryPayloadDestination.page
   Switch Decision Accept Level (MemoryPayloadDestination.same_entry snap a Member) Entry.
 case:(RFJointAddressTrip.aligned s r && RFJointDataVM.translating s);last reflexivity.
 case:(RFJointDataRights.success s load r);last reflexivity.
 refine (iff_trans _ (MemoryPayloadSuperpage.relevant _ _ _)).
 apply MemoryPayloadLimited.equivalent.
 by rewrite /MemoryPayloadAddress.operands /MemoryDataAddressReference.MemoryDataAddressReference.effective
    ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
End Snapshot.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Local Notation tick:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
Definition scope load:=forall st a r,
 C.state_at [::] final=Some st ->reached (location load) choices tick st ->
 first (rowset load) (C.current_values st)=Some a ->
 List.In r (bank load) ->corresponds a r ->condition load a r (C.current_values st).
Theorem reduction load:RFJointOriginalPayload.addressing choices inputs result load <->scope load.
Proof.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 split.
 - move=> H state a r Root On Pick In Pair. rewrite (S.root Snap) in Root.
   have Eq:=Some_inj Root. subst state.
   exact (proj1 (row_iff Snap load a r (locate _ _ _ Pick) In Pair) (H _ _ (S.root Snap) On Pick)).
 move=> H state a Root On Pick. rewrite (S.root Snap) in Root.
 have Eq:=Some_inj Root. subst state.
 have A:=locate _ _ _ Pick.
 have [r [In Pair]]:=pair _ _ (N.all_list_member _ _ _ _ (table load) A).
 exact (proj2 (row_iff Snap load a r A In Pair) (H _ _ _ (S.root Snap) On Pick In Pair)).
Qed.
End Run.
End RFJointPhysicalPayload.


From NutFixed Require Import MemoryPayloadResolved MemoryPayloadConsumed MemoryPayloadPick MemoryPayloadObserved.
Module RFJointPhysicalObserved.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFJointPhysicalPayload MemoryPayloadBlend LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation bank:=MemoryLaneReports.MemoryLaneReports.bank.
Local Notation rowset:=MemoryPayloadAddress.rows.
Local Notation raw:=MemoryDataAddressReference.MemoryDataAddressReference.raw.
Local Notation physical:=RFJointAddressTrip.addr.
Local Notation location:=RFJointAddressTrip.ports.
Local Notation level:=RFJointDataLeaf.height.
Local Notation entry:=RFJointDataLeaf.entry.
Local Notation wires:=RFJointDataLeaf.wires.
Local Notation parent:=MemoryPayloadConsumed.parent.
Local Notation matches:=MemoryPayloadSuperpage.matches.
Local Notation operand:=MemoryPayloadAddress.operands.
Definition linked a r:=corresponds a r ==> (raw a==physical (location r)).
Lemma table load:all (fun a=>all (linked a) (bank load)) (rowset load).
Proof. destruct load;vm_compute;reflexivity. Qed.
Definition effective s past r:=MemoryDataAddressReference.MemoryDataAddressReference.effective
 (RFJointDataBase.before past s r) (RFJointDataBase.offset s).
Local Notation ht:=MemoryPayloadResolved.height.
Local Notation pte:=MemoryPayloadResolved.entry.
Local Notation flag:=RFJointDataRights.flag.
Definition permitted s (load:bool) word:=
 let b:=extract 7 0 word in
 RFJointDataRights.common s b &&
 (if load then flag 1 b || (flag 19 (RFJointDataVM.mstatus s) && flag 3 b) else flag 2 b).
Definition success s load past:=
 (ht s past!=from_nat 2 3) &&
 (permitted s load (pte s past) &&
   (andB (RFJointFetchCondition.mask (ht s past)) (extract 53 10 (pte s past))==zeros 44)).
From NutFixed Require Import RFPortJointSatpVisible.
Definition translating s past:=
 (extract 63 60 (RFJointSatpLedger.spec past)==from_nat 4 8) && (RFJointDataVM.mode s!=from_nat 2 3).
Definition requirement load r s past:Prop:=
 let va:=effective s past r in let h:=ht s past in
 if RFJointDataBase.aligned (RFJointDataBase.before past s) s r && translating s past
 then (if success s load past
    then exists word,MemoryPayloadConsumed.consumed (parent h) s past word /\ matches h word va
    else MemoryPayloadAddress.report va=va)
 else MemoryCanonicalAddress39.canonical va.
Lemma unique l s past x y:MemoryPayloadConsumed.consumed l s past x ->
 MemoryPayloadConsumed.consumed l s past y -> x=y.
Proof.
 move=> [a [p [X [_ V]]]] [b [q [Y [_ W]]]].
 rewrite X in Y. injection Y as A B. subst b q. by rewrite V W.
Qed.
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Variables (init:C.sample) (start:C.circuit_state) (xs:seq C.sample) (past:seq Store.t).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start.
Hypothesis Log:RFObservation.logged choices start xs states (s::past).
Hypothesis Earlier:RFJointCycle.all_before RFJointJumpBase.effects past.
Theorem row load a r:List.In a (rowset load) ->List.In r (bank load) ->corresponds a r ->
 (condition load a r s <->requirement load r s past).
Proof.
 move=> A In Pair.
 have Link:=N.all_list_member _ _ _ _ (N.all_list_member _ _ _ _ (table load) A) In.
 have Raw:=eqP (implyP Link Pair).
 have Member:List.In a (MemoryDataAddressReference.MemoryDataAddressReference.st ++ MemoryDataAddressReference.MemoryDataAddressReference.ld).
 { apply List.in_or_app. destruct load;[by right|by left]. }
 have VA:operand a s=effective s past r.
 { have [_ Def]:=RFJointDataBase.lanes snap a Member.
   rewrite Raw (RFJointDataBase.address snap r
     (N.all_list_member _ _ _ _ (RFJointDataBase.aliases _) In)
     (N.all_list_member _ _ _ _ (RFJointDataBase.table _) In))
     (RFJointDataBase.old_values RFJointJumpBase.effects RFJointJumpBase.valid
      choices init start xs states s past Init Log Earlier r) in Def.
   exact (Logic.eq_sym Def). }
 have /andP[_ /andP[_ /andP[_ /andP[/eqP Level /eqP Entry]]]]:=Pair.
 have [Depth Value]:=MemoryPayloadResolved.actual snap init start xs past Init Log a Member.
 rewrite Level in Depth. rewrite Level Entry in Value.
 have Decision:RFJointDataRights.success s load r=success s load past.
 { rewrite /RFJointDataRights.success /success -Depth.
   case Ok:(Store.acc (level (wires r)) s!=from_nat 2 3);last reflexivity.
   have Present:Store.acc (level (wires r)) s<>from_nat 2 3.
   { move=> Bad. by rewrite Bad eq_refl in Ok. }
   by rewrite /RFJointDataRights.permitted /RFJointDataRights.octet (Value Present). }
 have Align:RFJointAddressTrip.aligned s r=RFJointDataBase.aligned (RFJointDataBase.before past s) s r.
 { rewrite (RFJointDataBase.alignment snap r
     (N.all_list_member _ _ _ _ (RFJointDataBase.aliases _) In)
     (N.all_list_member _ _ _ _ (RFJointDataBase.table _) In)).
   by rewrite /RFJointDataBase.aligned /RFJointDataBase.sum3
     (RFJointDataBase.old_values RFJointJumpBase.effects RFJointJumpBase.valid
      choices init start xs states s past Init Log Earlier r). }
 have Sat:Store.acc 21029%num s=RFJointSatpLedger.spec past.
 { have [p [prev [k [u [Tail [Y [_ Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
   have [_ [_ [_ [old [Root [[_ [_ B]] _]]]]]]:=RFJointSatpLedger.history _ _ _ _ _ _ Init Tail.
   refine (Logic.eq_trans (CSRPortPhysical.CSRPortPhysical.current snap CSRPortPhysical.CSRPortPhysical.RSatp) _).
   change (CSRPortData.CSRPortData.read s 11069%num=RFJointSatpLedger.spec past).
   rewrite /CSRPortData.CSRPortData.read Y (proj2 (proj2 (RFJointSatpLedger.carry u Eval old Root))) B.
   exact (Logic.eq_sym (RFJointSatpLedger.canon _ (RFJointSatpLedger.spec_size _))). }
 have VM:RFJointDataVM.translating s=translating s past.
 { by rewrite /RFJointDataVM.translating /RFJointDataVM.sv39 Sat. }
 rewrite /condition /requirement VA -Align -VM -Decision -Depth.
 case:(RFJointAddressTrip.aligned s r && RFJointDataVM.translating s);last reflexivity.
 case Good:(RFJointDataRights.success s load r);last reflexivity.
 have /andP[Height /andP[/andP[/andP[/andP[Valid _] _] _] _]]:=Good.
 have H:Store.acc (off a 55%num) s<>from_nat 2 3.
 { rewrite Level. move=> Eq. by rewrite Eq eq_refl in Height. }
 have V:MemoryPayloadPick.valid (Store.acc (off a 157%num) s).
 { rewrite Entry. exact Valid. }
 have [_ Actual]:=MemoryPayloadConsumed.actual snap init start xs past Init Log a Member H V.
 rewrite Level Entry in Actual.
 split.
 - move=> Compare. exists (Store.acc (entry (wires r)) s). exact (conj Actual Compare).
 move=> [word [Seen Compare]]. by rewrite (unique _ _ _ _ _ Actual Seen).
Qed.
End Snapshot.
Section Run.
Import MemoryPayloadEndpoint ActualFlatEdgeView ActualRegisterLane CheckerWiring.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Local Notation tick:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
Hypothesis Frames:forall start xs states past,ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs states past ->
 forall tail,samples inputs=xs++tail -> RFJointCycle.all_before RFJointJumpBase.effects past.
Definition scope load:=forall start past st a r,
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) final (C.current_values st::past) ->
 C.state_at [::] final=Some st ->reached (MemoryPayloadEndpoint.location load) choices tick st ->
 MemoryPayloadAddress.first_hit (rowset load) (C.current_values st)=Some a ->
 List.In r (bank load) ->corresponds a r ->requirement load r (C.current_values st) past.
Theorem reduction load:RFJointPhysicalPayload.scope choices inputs result load <->scope load.
Proof.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 have Prior:forall start past,ProtocolRun.initial_run choices inputs start ->
   RFObservation.logged choices start (samples inputs) final (C.current_values st::past) ->
   RFJointCycle.all_before RFJointJumpBase.effects past.
 { move=> start past Init Log.
   have [p [s [k [u [Tail [_ [Eq _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
   exact (Frames start p s past Init Tail [::k] ltac:(by rewrite cats1 -Eq)). }
 split.
 - move=> H start past state a r Init Log Root On Pick In Pair.
   rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst state.
   exact (proj1 (row Snap _ start _ past Init Log (Prior _ _ Init Log) load a r
       (locate _ _ _ Pick) In Pair) (H st a r (S.root Snap) On Pick In Pair)).
 move=> H state a r Root On Pick In Pair.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst state.
 have Check:CheckerRows.CheckerRows.enabled (MemoryWidthReference.check load) choices tick st.
 { destruct load;[exact (MemoryPayloadGate.address Snap true On)|exact (MemoryPayloadGate.address Snap false On)]. }
 have [Live _]:=MemoryLaneReference.access Snap load
   (number (MemoryWidthReference.check load)) (MemoryWidthReference.reset load) ltac:(destruct load;exact Check).
 have [_ [stores [_ [[start [Init Log]] _]]]]:=RFObservation.generated_observation _ _ _ Run.
 destruct stores as [|y past].
 - have Idle:=proj1 (MemoryWidthOwner.warm _ _ _ _ _ _ Init Log).
   have Zero:=CSRPortResetFacts.CSRPortResetFacts.rooted Snap (Idle _ (S.root Snap)).
   change (~~is_zero (Store.acc 11610%num (C.current_values st))=true) in Live.
   rewrite (path_value Snap _ _ _ _ EventPortCommit.EventPortCommit.ref_valid)
     (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ Zero) in Live. discriminate Live.
 have [p [s [k [u [Tail [Y [Eq Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Last:=view_root u. rewrite (S.root Snap) in Last. have Same:=Some_inj Last.
 have Head:y=C.current_values st.
 { rewrite Y /lane_store. by rewrite -Same. }
 rewrite Head in Log.
 exact (proj2 (row Snap _ start _ past Init Log (Prior _ _ Init Log) load a r
    (locate _ _ _ Pick) In Pair) (H start past st a r Init Log (S.root Snap) On Pick In Pair)).
Qed.
End Run.
End RFJointPhysicalObserved.


From NutFixed Require Import MemoryPayloadComplete MemoryPayloadContext RFPortJointStatusVisible CSRPortModeLogic.
Module RFJointPhysicalContext.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFJointPhysicalPayload
 RFJointPhysicalObserved LoRunPrefixSamples.LoRunPrefixSamples MemoryPayloadEndpoint CheckerWiring.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation bank:=MemoryLaneReports.MemoryLaneReports.bank.
Local Notation rowset:=MemoryPayloadAddress.rows.
Local Notation ht:=MemoryPayloadResolved.height.
Local Notation pte:=MemoryPayloadResolved.entry.
Local Notation flag:=RFJointDataRights.flag.
Local Notation status:=RFJointStatusLedger.spec.
Local Notation mode:=MemoryPayloadContext.mode.
Definition rights old past (load:bool) word:=
 let b:=extract 7 0 word in
 let tier:=mode old past in
 (~~((tier==[::false;false]) && ~~flag 4 b) &&
 ~~(((tier==[::true;false]) && flag 4 b) && ~~flag 18 (status past))) &&
 (if load then flag 1 b || (flag 19 (status past) && flag 3 b) else flag 2 b).
Definition successful s load old past:=
 (ht s past!=from_nat 2 3) &&
 (rights old past load (pte s past) &&
   (andB (RFJointFetchCondition.mask (ht s past)) (extract 53 10 (pte s past))==zeros 44)).
Definition required load r s old rest:Prop:=
 let past:=old::rest in
 let va:=RFJointPhysicalObserved.effective s past r in
 if RFJointDataBase.aligned (RFJointDataBase.before past s) s r && MemoryPayloadContext.translating old past
 then (if successful s load old past
    then MemoryPayloadSuperpage.matches (ht s past) (pte s past) va
    else MemoryPayloadAddress.report va=va)
 else MemoryCanonicalAddress39.canonical va.
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Variables (init:C.sample) (start:C.circuit_state) (xs:seq C.sample) (old:Store.t) (rest:seq Store.t).
Local Notation past:=(old::rest).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start.
Hypothesis Log:RFObservation.logged choices start xs states (s::past).
Theorem row load r:
 (RFJointPhysicalObserved.requirement load r s past <->required load r s old rest).
Proof.
 have [_ [Status Priv]]:=MemoryPayloadContext.actual snap init start xs old rest Init Log.
 have Mode:RFJointDataVM.mode s=mode old past.
 { by rewrite /RFJointDataVM.mode /RFJointDataVM.mstatus Status Priv. }
 have VM:RFJointPhysicalObserved.translating s past=MemoryPayloadContext.translating old past.
 { by rewrite /RFJointPhysicalObserved.translating Mode. }
 have Decision:RFJointPhysicalObserved.success s load past=successful s load old past.
 { rewrite /RFJointPhysicalObserved.success /successful.
   case Has:(ht s past!=from_nat 2 3);last reflexivity.
   have Present:ht s past<>from_nat 2 3 by move=> Eq;rewrite Eq eq_refl in Has.
   have Good:flag 0 (extract 7 0 (pte s past))=true:=MemoryPayloadComplete.ready _ _ Present.
   by rewrite /RFJointPhysicalObserved.permitted /RFJointDataRights.common /rights Good Mode /RFJointDataVM.mstatus Status. }
 rewrite /RFJointPhysicalObserved.requirement /required VM Decision.
 case:(RFJointDataBase.aligned (RFJointDataBase.before past s) s r && MemoryPayloadContext.translating old past);last reflexivity.
 case Good:(successful s load old past);last reflexivity.
 have /andP[Has _]:=Good.
 have Present:ht s past<>from_nat 2 3 by move=> Eq;rewrite Eq eq_refl in Has.
 have Active:=MemoryPayloadComplete.active _ _ Present.
 split.
 - move=> [word [Seen Compare]]. by rewrite (RFJointPhysicalObserved.unique _ _ _ _ _ Active Seen).
 move=> Compare. exists (pte s past). exact (conj Active Compare).
Qed.
End Snapshot.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Local Notation tick:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
Definition scope load:=forall start old rest st a r,
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) final (C.current_values st::old::rest) ->
 C.state_at [::] final=Some st ->reached (MemoryPayloadEndpoint.location load) choices tick st ->
 MemoryPayloadAddress.first_hit (rowset load) (C.current_values st)=Some a ->
 List.In r (bank load) ->corresponds a r ->required load r (C.current_values st) old rest.
Theorem reduction load:RFJointPhysicalObserved.scope choices inputs result load <->scope load.
Proof.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 split.
 - move=> H start old rest state a r Init Log Root On Pick In Pair.
   rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst state.
   exact (proj1 (row Snap _ start _ old rest Init Log load r)
       (H start _ st a r Init Log (S.root Snap) On Pick In Pair)).
 move=> H start past state a r Init Log Root On Pick In Pair.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst state.
 destruct past as [|old rest].
 - have Check:CheckerRows.CheckerRows.enabled (MemoryWidthReference.check load) choices tick st.
   { destruct load;[exact (MemoryPayloadGate.address Snap true On)|exact (MemoryPayloadGate.address Snap false On)]. }
   have [Live _]:=MemoryLaneReference.access Snap load
      (number (MemoryWidthReference.check load)) (MemoryWidthReference.reset load) ltac:(destruct load;exact Check).
   have Idle:=proj1 (MemoryWidthOwner.warm _ _ _ _ _ _ Init Log).
   have Zero:=CSRPortResetFacts.CSRPortResetFacts.rooted Snap (Idle _ (S.root Snap)).
   change (~~is_zero (Store.acc 11610%num (C.current_values st))=true) in Live.
   rewrite (path_value Snap _ _ _ _ EventPortCommit.EventPortCommit.ref_valid)
     (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ Zero) in Live. discriminate Live.
 exact (proj2 (row Snap _ start _ old rest Init Log load r)
     (H start old rest st a r Init Log (S.root Snap) On Pick In Pair)).
Qed.
End Run.
End RFJointPhysicalContext.


Module RFJointPageObserved.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFJointPhysicalPayload
 LoRunPrefixSamples.LoRunPrefixSamples ForwardNodes.CSRRead RFPortJointReportRows.RFJointReportRows.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation bank:=MemoryLaneReports.MemoryLaneReports.bank.
Local Notation rowset:=MemoryPayloadAddress.rows.
Local Notation ht:=MemoryPayloadResolved.height.
Local Notation pte:=MemoryPayloadResolved.entry.
Local Notation flag:=RFJointDataRights.flag.
Local Notation level:=RFJointDataLeaf.height.
Local Notation entry:=RFJointDataLeaf.entry.
Local Notation wires:=RFJointDataLeaf.wires.
Local Notation mode:=MemoryPayloadContext.mode.
Local Notation translating:=MemoryPayloadContext.translating.
Local Notation successful:=RFJointPhysicalContext.successful.
Local Notation aligned:=RFJointOffsetAddress.aligned.
Local Notation hit:=RFJointAccessReduce.on_lane.
Definition represented load r:=has (fun a=>corresponds a r) (rowset load).
Lemma table load:all (represented load) (bank load).
Proof. destruct load;vm_compute;reflexivity. Qed.
Lemma find r xs:has (fun a=>corresponds a r) xs ->
 exists a,List.In a xs /\ corresponds a r.
Proof.
 elim:xs=>[|a rest IH];first by [].
 move/orP=>[Good|Late].
 - exists a. by split;first left.
 have [b [In Good]]:=IH Late. exists b. by split;first right.
Qed.
Definition attempted get y load:=has (fun r=>hit y r && aligned get y r) (bank load).
Definition condition get w x y past:=
 let stores:=w::x::past in
 (RFJointAccessReduce.memory y && (Store.acc 80458%num x==[::true;false])) =
 (translating w stores &&
  ((attempted get y true && ~~successful y true w stores) ||
   (attempted get y false && ~~successful y false w stores))).
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Variables (init:C.sample) (start:C.circuit_state) (xs:seq C.sample) (w x:Store.t) (past:seq Store.t).
Local Notation stores:=(w::x::past).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start.
Hypothesis Log:RFObservation.logged choices start xs states (s::stores).
Lemma context:RFJointDataVM.mstatus s=RFJointStatusLedger.spec stores /\
 RFJointDataVM.mode s=mode w stores /\ RFJointDataVM.translating s=translating w stores.
Proof.
 have [Sat [Status Priv]]:=MemoryPayloadContext.actual snap init start xs w (x::past) Init Log.
 have Mode:RFJointDataVM.mode s=mode w stores.
 { by rewrite /RFJointDataVM.mode /RFJointDataVM.mstatus Status Priv. }
 split;first exact Status. split;first exact Mode.
 by rewrite /RFJointDataVM.translating /RFJointDataVM.sv39 Sat Mode.
Qed.
Lemma result load r:List.In r (bank load) ->
 RFJointDataRights.success s load r=successful s load w stores.
Proof.
 move=> In.
 have [a [A /andP[_ /andP[_ /andP[_ /andP[/eqP Level /eqP Entry]]]]]]:=
    find r _ (N.all_list_member _ _ _ _ (table load) In).
 have Member:List.In a (MemoryDataAddressReference.MemoryDataAddressReference.st ++ MemoryDataAddressReference.MemoryDataAddressReference.ld).
 { apply List.in_or_app. destruct load;[by right|by left]. }
 have [Depth Value]:=MemoryPayloadResolved.actual snap init start xs stores Init Log a Member.
 rewrite Level in Depth. rewrite Level Entry in Value.
 rewrite /RFJointDataRights.success /RFJointPhysicalContext.successful Depth.
 case Has:(ht s stores!=from_nat 2 3);last reflexivity.
 have Present:ht s stores<>from_nat 2 3 by move=> Eq;rewrite Eq eq_refl in Has.
 have Good:flag 0 (extract 7 0 (pte s stores))=true:=MemoryPayloadComplete.ready _ _ Present.
 have Seen:Store.acc (level (wires r)) s<>from_nat 2 3 by rewrite Depth.
 have [Status [Mode _]]:=context.
 by rewrite /RFJointDataRights.permitted /RFJointDataRights.octet /RFJointDataRights.common
    /RFJointPhysicalContext.rights (Value Seen) Good Mode Status.
Qed.
Lemma reduce get load:
 has (RFJointOffsetAddress.missed get s load) (bank load)=
 (translating w stores && (attempted get s load && ~~successful s load w stores)).
Proof.
 have [_ [_ VM]]:=context.
 unfold attempted. have Values:=result load.
 move:Values. elim:(bank load)=>[|r rs IH] Values.
 - by case:(translating _ _).
 have Rest:=IH (fun q Member=>Values q (or_intror Member)).
 change ((RFJointOffsetAddress.missed get s load r || has (RFJointOffsetAddress.missed get s load) rs)=
    (translating w stores &&
      ((hit s r && aligned get s r || has (fun q=>hit s q && aligned get s q) rs) && ~~successful s load w stores))).
 rewrite Rest /RFJointOffsetAddress.missed VM (Values r (or_introl Logic.eq_refl)) /hit.
 by case:(translating _ _);case:(successful _ _ _ _);case:(enabled _ _);case:(aligned _ _ _);case:(has _ _).
Qed.
Theorem equivalent get:
 (RFJointPageScope.condition get x s <->condition get w x s past).
Proof.
 rewrite /RFJointPageScope.condition /condition (reduce get true) (reduce get false).
 have dist (m a b c:bool): (m=(a && b || a && c)) <-> (m=(a && (b || c))).
 { case:a;exact (iff_refl _). }
 exact (dist _ _ _ _).
Qed.
End Snapshot.
Theorem logged choices init start xs final w x y past get:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (y::w::x::past) ->
 (RFJointPageScope.condition get x y <->condition get w x y past).
Proof.
 move=> Init Log.
 have [p [prior [k [u [_ [Y _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 subst y. exact (equivalent (RFStorage.snapshot u) init start xs w x past Init Log get).
Qed.
End RFJointPageObserved.


Module RFJointPageInstruction.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFJointPhysicalPayload
 LoRunPrefixSamples.LoRunPrefixSamples ForwardNodes.CSRRead RFPortJointReportRows.RFJointReportRows.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation bank:=MemoryLaneReports.MemoryLaneReports.bank.
Local Notation rowset:=MemoryPayloadAddress.rows.
Local Notation read:=CSRPortRS1Bank.CSRPortRS1Bank.select.
Local Notation index:=MemoryPayloadFields.MemoryPayloadFields.first_idx.
Local Notation form:=MemoryPayloadKind.MemoryPayloadKind.form.
Local Notation imm:=RFJointOffsetPacket.immediate.
Local Notation attempted:=RFJointPageObserved.attempted.
Local Notation aligned:=RFJointOffsetAddress.aligned.
Local Notation hit:=RFJointAccessReduce.on_lane.
Definition base past inst r:=C.fit (Fuint 64)
 (read (fun i=>RFJoint.before i past) (index (form (decode r)) inst)).
Definition address past inst r:=MemoryDataAddressReference.MemoryDataAddressReference.effective
 (base past inst r) (low 64 (imm (decode r) inst)).
Definition required load r s old rest:Prop:=
 let past:=old::rest in let inst:=Store.acc 19145%num s in let va:=address past inst r in
 if aligned (base past inst) s r && MemoryPayloadContext.translating old past
 then (if RFJointPhysicalContext.successful s load old past
    then MemoryPayloadSuperpage.matches (MemoryPayloadResolved.height s past) (MemoryPayloadResolved.entry s past) va
    else MemoryPayloadAddress.report va=va)
 else MemoryCanonicalAddress39.canonical va.
Lemma pulse xs s a:MemoryPayloadAddress.first_hit xs s=Some a ->
 is_zero (Store.acc (MemoryDataAddressReference.MemoryDataAddressReference.decode a) s)=false.
Proof.
 elim:xs=>[|q tail IH];first discriminate.
 cbn [MemoryPayloadAddress.first_hit].
 case Z:(is_zero _);first exact IH.
 move=> E. have Eq:=Some_inj E. by subst a.
Qed.
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Local Notation inst:=(Store.acc 19145%num s).
Hypothesis Live:enabled s 11610%num=true.
Lemma source load r past:List.In r (bank load) ->is_zero (Store.acc (decode r) s)=false ->
 RFJointDataBase.before past s r=base past inst r.
Proof.
 move=> In On.
 have Member:=N.all_list_member _ _ _ _ (MemoryLaneReference.MemoryLaneReference.membership load) In.
 exact (RFJointMemoryPorts.base snap _ Member On (negbTE Live) load r past In Logic.eq_refl).
Qed.
Theorem row load r old rest:List.In r (bank load) ->is_zero (Store.acc (decode r) s)=false ->
 (RFJointPhysicalContext.required load r s old rest <->required load r s old rest).
Proof.
 move=> In On.
 have Member:=N.all_list_member _ _ _ _ (MemoryLaneReference.MemoryLaneReference.membership load) In.
 have Offset:=RFJointOffsetPacket.actual snap (decode r) Member Live On.
 have Base:=source load r (old::rest) In On.
 rewrite /RFJointPhysicalContext.required /required /RFJointPhysicalObserved.effective /address
   /RFJointDataBase.aligned /aligned /RFJointDataBase.sum3 /RFJointOffsetAddress.sum3
   /RFJointDataBase.offset Base Offset.
 by rewrite (low_low _ (Logic.eq_refl true:3<=64)).
Qed.
Theorem lanes load past:
 attempted (RFJointDataBase.before past s) s load=attempted (base past inst) s load.
Proof.
 unfold RFJointPageObserved.attempted.
 have Get:=fun r (In:List.In r (bank load))=>source load r past In.
 move:Get. elim:(bank load)=>[|r rs IH] Get;first reflexivity.
 have Tail:=IH (fun q M=>Get q (or_intror M)).
 cbn [has]. rewrite Tail /hit /enabled.
 case On:(is_zero (Store.acc (decode r) s));first reflexivity.
 by rewrite /aligned /RFJointOffsetAddress.sum3 (Get r (or_introl Logic.eq_refl) On).
Qed.
End Snapshot.
Section Run.
Import MemoryPayloadEndpoint.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Local Notation tick:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
Definition scope load:=forall start old rest st a r,
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) final (C.current_values st::old::rest) ->
 C.state_at [::] final=Some st ->reached (MemoryPayloadEndpoint.location load) choices tick st ->
 MemoryPayloadAddress.first_hit (rowset load) (C.current_values st)=Some a ->
 List.In r (bank load) ->corresponds a r ->required load r (C.current_values st) old rest.
Theorem reduction load:RFJointPhysicalContext.scope choices inputs result load <->scope load.
Proof.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 have Link:forall old rest state a r,C.state_at [::] final=Some state ->
   reached (MemoryPayloadEndpoint.location load) choices tick state ->
   MemoryPayloadAddress.first_hit (rowset load) (C.current_values state)=Some a ->
   List.In r (bank load) ->corresponds a r ->
   (RFJointPhysicalContext.required load r (C.current_values state) old rest <->
    required load r (C.current_values state) old rest).
 { move=> old rest state a r Root On Pick In Pair.
   rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst state.
   have Check:CheckerRows.CheckerRows.enabled (MemoryWidthReference.check load) choices tick st.
   { destruct load;[exact (MemoryPayloadGate.address Snap true On)|exact (MemoryPayloadGate.address Snap false On)]. }
   have [Live _]:=MemoryLaneReference.access Snap load
      (number (MemoryWidthReference.check load)) (MemoryWidthReference.reset load) ltac:(destruct load;exact Check).
   have /andP[/eqP D _]:=Pair. have Pulse:=pulse _ _ _ Pick. rewrite D in Pulse.
   exact (row Snap Live load r old rest In Pulse). }
 split;move=> H start old rest state a r Init Log Root On Pick In Pair.
 - exact (proj1 (Link old rest _ _ _ Root On Pick In Pair) (H _ _ _ _ _ _ Init Log Root On Pick In Pair)).
 exact (proj2 (Link old rest _ _ _ Root On Pick In Pair) (H _ _ _ _ _ _ Init Log Root On Pick In Pair)).
Qed.
End Run.
End RFJointPageInstruction.


From NutFixed Require Import MemoryPayloadOrder.
Module RFJointPageOrder.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFJointPhysicalPayload
 LoRunPrefixSamples.LoRunPrefixSamples RFPortJointReportRows.RFJointReportRows MemoryPayloadEndpoint.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation bank:=MemoryLaneReports.MemoryLaneReports.bank.
Local Notation rowset:=MemoryPayloadAddress.rows.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Local Notation tick:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
Definition scope load:=forall start old rest st a r,
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) final (C.current_values st::old::rest) ->
 C.state_at [::] final=Some st ->reached (MemoryPayloadEndpoint.location load) choices tick st ->
 MemoryPayloadOrder.first (rowset load) (Store.acc 19145%num (C.current_values st))=Some a ->
 List.In r (bank load) ->corresponds a r ->RFJointPageInstruction.required load r (C.current_values st) old rest.
Theorem reduction load:RFJointPageInstruction.scope choices inputs result load <->scope load.
Proof.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 split;move=> H start old rest state a r Init Log Root On Pick In Pair;
  rewrite (S.root Snap) in Root;have Same:=Some_inj Root;subst state.
 - rewrite -(MemoryPayloadOrder.actual Snap load) in Pick.
   exact (H _ _ _ _ _ _ Init Log (S.root Snap) On Pick In Pair).
 rewrite (MemoryPayloadOrder.actual Snap load) in Pick.
 exact (H _ _ _ _ _ _ Init Log (S.root Snap) On Pick In Pair).
Qed.
End Run.
End RFJointPageOrder.


From NutFixed Require Import MemoryPayloadPending.
Module RFJointPagePending.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFJointPrivilegeWindow
 LoRunPrefixSamples.LoRunPrefixSamples CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation waiting:=MemoryPayloadPending.history.
Local Notation attempted:=RFJointPageObserved.attempted.
Local Notation translating:=MemoryPayloadContext.translating.
Local Notation successful:=RFJointPhysicalContext.successful.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Local Notation origin:=CSRPortEventTrace.CSRPortEventTrace.origin.
Definition condition w x y past:=
 let stores:=w::x::past in let get:=RFJointPageInstruction.base stores (Store.acc 19145%num y) in
 (RFJointAccessReduce.memory y && waiting past) =
 (translating w stores &&
  ((attempted get y true && ~~successful y true w stores) ||
   (attempted get y false && ~~successful y false w stores))).
Theorem source choices init start xs final w x y past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (y::w::x::past) ->
 active y 11610%num=true ->
 (RFJointPageScope.condition (RFJointDataBase.before (w::x::past) y) x y <->condition w x y past).
Proof.
 move=> Init Log Live.
 refine (iff_trans (RFJointPageObserved.logged choices init start xs final w x y past _ Init Log) _).
 have [p [s [k [u [Tail [Y _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [t [j [v [Before _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 rewrite /RFJointPageObserved.condition (MemoryPayloadPending.actual choices init start Init q t x past Before).
 subst y. rewrite (RFJointPageInstruction.lanes (RFStorage.snapshot u) Live true (w::x::past))
    (RFJointPageInstruction.lanes (RFStorage.snapshot u) Live false (w::x::past)). exact (iff_refl _).
Qed.
Definition request choices start path (_ _:C.circuit_state) final x y:=
 forall w past,RFObservation.logged choices start path final (y::w::x::past) ->
 active y 11610%num=true ->
 let d:=origin past in
 (RFJointEventOverride.reserved x -> RFJointIRQSource.masked d /\ RFJointAccessPC.allowed d) /\
 csr_scope x y /\ RFJointFetchCondition.permitted y /\ condition w x y past.
Theorem equivalent choices inputs:
 (windows choices inputs (prior_request choices) <->windows choices inputs (request choices)).
Proof.
 split;move=> H start xs i j k rest older s0 s1 s2 v w u Init Split Trace EX Mid WB a past Log Live;
  have [A [B [D E]]]:=H _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB a past Log Live.
 - exact (conj A (conj B (conj D (proj1 (source choices _ start _ _ _ _ _ _ Init Log Live) E)))).
 exact (conj A (conj B (conj D (proj2 (source choices _ start _ _ _ _ _ _ Init Log Live) E)))).
Qed.
End RFJointPagePending.


From NutFixed Require Import MemoryPayloadOpcode.
Module RFJointPageOpcode.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFJointPrivilegeWindow
 LoRunPrefixSamples.LoRunPrefixSamples CSRPortData.CSRPortData RFPortJointReportRows.RFJointReportRows.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation bank:=MemoryLaneReports.MemoryLaneReports.bank.
Local Notation pick:=MemoryPayloadOpcode.selected.
Local Notation waiting:=MemoryPayloadPending.history.
Local Notation translating:=MemoryPayloadContext.translating.
Local Notation successful:=RFJointPhysicalContext.successful.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Local Notation origin:=CSRPortEventTrace.CSRPortEventTrace.origin.
Definition aligned past inst r:=
 let n:=RFJointAddressTrip.exponent (RFJointAddressTrip.width (RFJointAddressTrip.ports r)) in
 let base:=RFJointPageInstruction.base past inst r in
 let imm:=RFJointOffsetPacket.immediate (decode r) inst in
 low n (low 3 (LoFirrtl.addB_ext (low 3 base) (low 3 imm)))==zeros n.
Definition attempted past inst load:=has (fun r=>pick (decode r) inst && aligned past inst r) (bank load).
Definition memory inst:=has (fun r=>pick (decode r) inst) (bank true) ||
 has (fun r=>pick (decode r) inst) (bank false).
Definition condition w x y past:=
 let stores:=w::x::past in let inst:=Store.acc 19145%num y in
 (memory inst && waiting past) =
 (translating w stores &&
  ((attempted stores inst true && ~~successful y true w stores) ||
   (attempted stores inst false && ~~successful y false w stores))).
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Local Notation inst:=(Store.acc 19145%num s).
Lemma line load r:List.In r (bank load) ->
 RFJointAccessReduce.on_lane s r=pick (decode r) inst.
Proof.
 move=> In. exact (MemoryPayloadOpcode.actual snap _
 (N.all_list_member _ _ _ _ (MemoryLaneReference.MemoryLaneReference.membership load) In)).
Qed.
Lemma lanes past load:
 has (RFJointAccessReduce.on_lane s) (bank load)=has (fun r=>pick (decode r) inst) (bank load) /\
 RFJointPageObserved.attempted (RFJointPageInstruction.base past inst) s load=attempted past inst load.
Proof.
 unfold RFJointPageObserved.attempted,attempted.
 have All:=line load. move:All. elim:(bank load)=>[|r rs IH] All;first by split.
 have [A B]:=IH (fun q M=>All q (or_intror M)).
 cbn [has]. rewrite (All r (or_introl Logic.eq_refl)) A B. split;reflexivity.
Qed.
Theorem source w x past:RFJointPagePending.condition w x s past <->condition w x s past.
Proof.
 have [A B]:=lanes (w::x::past) true. have [D E]:=lanes (w::x::past) false.
 rewrite /RFJointPagePending.condition /condition /RFJointAccessReduce.memory /memory A B D E. exact (iff_refl _).
Qed.
End Snapshot.
Definition request choices start path (_ _:C.circuit_state) final x y:=
 forall w past,RFObservation.logged choices start path final (y::w::x::past) ->
 active y 11610%num=true ->
 let d:=origin past in
 (RFJointEventOverride.reserved x -> RFJointIRQSource.masked d /\ RFJointAccessPC.allowed d) /\
 csr_scope x y /\ RFJointFetchCondition.permitted y /\ condition w x y past.
Theorem equivalent choices inputs:
 (windows choices inputs (RFJointPagePending.request choices) <->windows choices inputs (request choices)).
Proof.
 split;move=> H start xs i j k rest older s0 s1 s2 v w u Init Split Trace EX Mid WB a past Log Live;
  have [A [B [D E]]]:=H _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB a past Log Live.
 - exact (conj A (conj B (conj D (proj1 (source (RFStorage.snapshot u) _ _ _ ) E)))).
 exact (conj A (conj B (conj D (proj2 (source (RFStorage.snapshot u) _ _ _ ) E)))).
Qed.
End RFJointPageOpcode.


From NutFixed Require Import MemoryPayloadRetire.
Module RFJointPageRetire.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFJointPrivilegeWindow
 LoRunPrefixSamples.LoRunPrefixSamples CSRPortData.CSRPortData RFPortJointReportRows.RFJointReportRows.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation bank:=MemoryLaneReports.MemoryLaneReports.bank.
Local Notation pick:=MemoryPayloadOpcode.selected.
Local Notation waiting:=MemoryPayloadPending.history.
Local Notation translating:=MemoryPayloadContext.translating.
Local Notation successful:=RFJointPhysicalContext.successful.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Local Notation origin:=CSRPortEventTrace.CSRPortEventTrace.origin.
Definition word x:=CSRPortThreeView.CSRPortThreeView.payload (C.fit (Fuint 64) (Store.acc 8408%num x)).
Local Notation memory:=RFJointPageOpcode.memory.
Local Notation attempted:=RFJointPageOpcode.attempted.
Definition condition w x y past:=
 let stores:=w::x::past in let word:=word x in
 (memory word && waiting past) =
 (translating w stores &&
  ((attempted stores word true && ~~successful y true w stores) ||
   (attempted stores word false && ~~successful y false w stores))).
Section Triple.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store u).
Theorem source a past:active y 11610%num=true ->RFJointFetchCondition.permitted y ->
 (RFJointPageOpcode.condition a x y past <->condition a x y past).
Proof.
 move=> Live D. have Fetched:=proj2 (RFJointFetchCondition.iff_success (RFStorage.snapshot u)) D.
 rewrite /RFJointPageOpcode.condition /condition (MemoryPayloadRetire.actual v w u (negbTE Live))
    /MemoryPayloadRetire.instruction (negbTE Fetched). exact (iff_refl _).
Qed.
End Triple.
Definition request choices start path (_ _:C.circuit_state) final x y:=
 forall w past,RFObservation.logged choices start path final (y::w::x::past) ->
 active y 11610%num=true ->
 let d:=origin past in
 (RFJointEventOverride.reserved x -> RFJointIRQSource.masked d /\ RFJointAccessPC.allowed d) /\
 csr_scope x y /\ RFJointFetchCondition.permitted y /\ condition w x y past.
Theorem equivalent choices inputs:
 (windows choices inputs (RFJointPageOpcode.request choices) <->windows choices inputs (request choices)).
Proof.
 split;move=> H start xs i j k rest older s0 s1 s2 v w u Init Split Trace EX Mid WB a past Log Live;
  have [A [B [D E]]]:=H _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB a past Log Live.
 - exact (conj A (conj B (conj D (proj1 (source v w u a past Live D) E)))).
 exact (conj A (conj B (conj D (proj2 (source v w u a past Live D) E)))).
Qed.
End RFJointPageRetire.


From NutFixed Require Import RFPortJointIRQLatest RFPortJointIRQReadback RFPortJointIRQExactRead
 RFPortJointIRQSpecialRead RFPortJointIRQVisible RFPortJointIRQStep RFPortJointIRQInduction
 RFPortJointSatpVisible RFPortJointMisaVisible.
Module RFJointSelectedSources.
Import RFJointIRQLedger RFJointIRQLatest RFJointIRQFootprint.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Definition prior (y w x:Store.t) past :=
 (Store.acc 19671%num y=from_nat 12 384 -> RFJointIRQSpecialRead.translation past (w::x::past)) /\
 (Store.acc 19671%num y=from_nat 12 769 -> RFJointIRQSpecialRead.architecture past) /\
 forall b,Store.acc 19671%num y=RFJointIRQPrior.addr b false ->clean b past (tagged (w::x::past)).
Definition fields choices inputs :=
 RFJointIRQWindow.fields choices inputs /\
 selected_windows choices inputs RFJointJumpBase.effects (fun _=>prior).
Lemma inputs_iff choices inputs:
 fields choices inputs <->RFJointIRQWindow.narrowed choices inputs.
Proof.
 split;move=> [Other Rows];split.
 - exact Other.
 - move=> start xs states y w x older tail Init Seq Log Live Fire Own EX f lane k Common Id In Sel Hit Mode Earlier.
   have [T [M Bits]]:=Rows _ _ _ _ _ _ _ _ Init Seq Log Live Fire Own EX f lane k Common Id In Sel Hit Mode Earlier.
   exact (conj T (conj M (fun b A=>proj2 (readback b false _ _) (Bits b A)))).
 - exact Other.
 move=> start xs states y w x older tail Init Seq Log Live Fire Own EX f lane k Common Id In Sel Hit Mode Earlier.
 have [T [M Bits]]:=Rows _ _ _ _ _ _ _ _ Init Seq Log Live Fire Own EX f lane k Common Id In Sel Hit Mode Earlier.
 exact (conj T (conj M (fun b A=>proj1 (readback b false _ _) (Bits b A)))).
Qed.
Definition outputs choices inputs result :=
 RFJointSatpLedger.scope choices inputs result /\
 RFJointMisaLedger.scope choices inputs result /\
 forall b sup,RFJointIRQInduction.on_check b sup choices inputs result
    (fun ss=>clean b (behead (behead ss)) (samples_at_output ss)).
Lemma outputs_iff choices inputs result:
 RFJointIRQOutcome.outputs choices inputs result <->outputs choices inputs result.
Proof.
 split;move=> [T [M H]];refine (conj T (conj M _));move=> b sup start stores state Init Log Root On.
 - exact (proj1 (output b stores) (H b sup _ _ _ Init Log Root On)).
 exact (proj2 (output b stores) (H b sup _ _ _ Init Log Root On)).
Qed.
End RFJointSelectedSources.


From NutFixed Require Import MemoryPayloadReplayEndpoint MemoryPayloadReplay MemoryPayloadTraverse
 MemoryPayloadRetire MemoryPayloadOpcode MemoryPayloadReference MemoryPayloadValid RFPortJointSatpVisible
 TLBAddressRunScope TLBAddressQueueMemory.
Module RFJointWalkReplay.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 LoRunPrefixSamples.LoRunPrefixSamples RFPortJointReportRows.RFJointReportRows
 TLBAddressQueueMemory.TLBAddressQueueMemory.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Local Opaque MemoryPayloadReference.arm MemoryPayloadReplay.source MemoryPayloadTraverse.visited MemoryPayloadOpcode.selected.
Local Notation dec:=RFPortJointReportRows.RFJointReportRows.decode.
Local Notation bank:=MemoryLaneReports.MemoryLaneReports.bank.
Local Notation raw:=RFJointAddressTrip.addr.
Local Notation location:=RFJointAddressTrip.ports.
Local Notation test:=TLBAddressRunScope.check.
Local Notation check:=CheckerRows.CheckerRows.enabled.
Local Notation pick:=MemoryPayloadOpcode.selected.
Local Notation fields:=MemoryPayloadReplayEndpoint.fields.
Local Notation address:=RFJointPageInstruction.address.
Local Notation source:=MemoryPayloadReplay.source.
Local Notation core:=RFJointSatpLedger.core.
Local Notation spec:=RFJointSatpLedger.spec.
Definition word x:=CSRPortThreeView.CSRPortThreeView.payload (C.fit (Fuint 64) (Store.acc 8408%num x)).
Definition walk l y z x past:Prop:=
 let stores:=z::x::past in
 MemoryPayloadTraverse.visited l y stores /\
 exists load r,List.In r (bank load) /\ pick (dec r) (word x)=true /\
 source core (spec stores) l y stores (address stores (word x) r).
Definition matches (q:VarOrder.T*VarOrder.T) r:=(raw (location r)==q.1) && (dec r==q.2).
Lemma columns:all (fun q=>has (matches q) (bank true)||has (matches q) (bank false))
 MemoryPayloadValid.rows.
Proof. vm_compute;reflexivity. Qed.
Lemma member a g rs:has (matches (a,g)) rs ->
 exists r,List.In r rs /\ raw (location r)=a /\ dec r=g.
Proof.
 elim:rs=>[|r rs IH];first by [].
 move/orP=>[/andP[/eqP X /eqP Y]|Late].
 - by exists r;split;[left|split].
 have [b [M Pair]]:=IH Late. exists b. split;first by right. exact Pair.
Qed.
Lemma access a g:List.In (a,g) MemoryPayloadValid.rows ->
 exists load r,List.In r (bank load) /\ raw (location r)=a /\ dec r=g.
Proof.
 move=> In. have /orP[H|H]:=N.all_list_member _ _ _ _ columns In.
 - exists true. exact (member a g _ H).
 exists false. exact (member a g _ H).
Qed.
Definition agrees (pair:VarOrder.T*VarOrder.T) r:=
 (raw (location r)==pair.1)==(decode r==pair.2).
Lemma table load:all (fun pair=>all (agrees pair) (bank load)) MemoryPayloadValid.rows.
Proof. destruct load;vm_compute;reflexivity. Qed.
Section Triple.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (wv:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation z:=(lane_store wv).
Local Notation y:=(lane_store u).
Variables (init:C.sample) (start:C.circuit_state) (xs:seq C.sample) (past:seq Store.t).
Local Notation stores:=(z::x::past).
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start.
Hypothesis Log:RFObservation.logged choices start xs s2 (y::stores).
Hypothesis Earlier:RFJointCycle.all_before RFJointJumpBase.effects stores.
Theorem sources l:check (test l) choices p2 (view_state u) ->
 (fields l (y::stores) <->walk l y z x past).
Proof.
 move=> On. have Snap:=RFStorage.snapshot u.
 have [Live [a [g [Key [In [Gate _]]]]]]:=MemoryPayloadReference.issuer Snap l On.
 have [read [b [B [A D]]]]:=access _ _ In.
 have CG:=N.all_list_member _ _ _ _ (MemoryLaneReference.MemoryLaneReference.membership read) B.
 rewrite D in CG. have [Real [One _]]:=MemoryLaneDecode.MemoryLaneDecode.unique Snap _ CG Gate.
 have Status:is_zero (Store.acc 75730%num y)=false.
 { case E:(is_zero (Store.acc 75730%num y));last reflexivity.
   exfalso. exact (Real (MemoryPayloadRetire.failed Snap Live E)). }
 have Word:Store.acc 19145%num y=word x.
 { by rewrite (MemoryPayloadRetire.actual v wv u Live) /MemoryPayloadRetire.instruction Status. }
 have Active:ForwardNodes.CSRRead.enabled y 11610%num=true by rewrite /ForwardNodes.CSRRead.enabled Live.
 have Code:forall load r,List.In r (bank load) ->
   ForwardNodes.CSRRead.enabled y (dec r)=pick (dec r) (word x).
 { move=> load r M. rewrite -Word. exact (MemoryPayloadOpcode.actual Snap _
     (N.all_list_member _ _ _ _ (MemoryLaneReference.MemoryLaneReference.membership load) M)). }
 have Addr:forall load r,List.In r (bank load) ->is_zero (Store.acc (dec r) y)=false ->
   Store.acc a y=address stores (word x) r.
 { move=> load r M Hit.
   have Member:=N.all_list_member _ _ _ _ (MemoryLaneReference.MemoryLaneReference.membership load) M.
   have Eq:=One _ Member Hit.
   have T:=N.all_list_member _ _ _ _ (N.all_list_member _ _ _ _ (table load) In) M.
   change (((raw (location r)==a)==(dec r==g))=true) in T.
   rewrite Eq eqxx in T. have Raw:=elimT eqP (elimT eqP T).
   rewrite -Raw (RFJointDataBase.address Snap r
      (N.all_list_member _ _ _ _ (RFJointDataBase.aliases _) M)
      (N.all_list_member _ _ _ _ (RFJointDataBase.table _) M)).
   rewrite (RFJointDataBase.old_values RFJointJumpBase.effects RFJointJumpBase.valid
      choices init start xs s2 y stores Init Log Earlier r).
   by rewrite /RFJointDataBase.offset (RFJointPageInstruction.source Snap Active load r _ M Hit)
      (RFJointOffsetPacket.actual Snap _ Member Active Hit) Word. }
 cbn [MemoryPayloadReplayEndpoint.fields]. rewrite Key. unfold walk.
 split.
 - move=> [Parents Src]. split;first exact Parents. exists read,b. split;first exact B.
   have H:is_zero (Store.acc (dec b) y)=false by rewrite D.
   split;first by rewrite -(Code _ _ B) /ForwardNodes.CSRRead.enabled H.
   by rewrite -(Addr _ _ B H).
 move=> [Parents [load [r [M [Pick Src]]]]]. split;first exact Parents.
 rewrite -(Code _ _ M) in Pick. by rewrite (Addr _ _ M (negbTE Pick)).
Qed.
End Triple.
Lemma phase_last inputs prefix sample:samples inputs=rcons prefix sample ->
 R.observation_phase inputs=F.Cycle (size prefix).
Proof.
 move=> Hist. have Count:size (samples inputs)=R.input_count inputs by rewrite /samples size_map size_iota.
 unfold R.observation_phase. rewrite -Count Hist size_rcons. reflexivity.
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Local Notation tick:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
Hypothesis Frames:forall start xs states past,ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs states past ->
 forall tail,samples inputs=xs++tail -> RFJointCycle.all_before RFJointJumpBase.effects past.
Definition accounted l stores:Prop:=
 match stores with
 |y::z::x::past=>walk l y z x past
 |_=>False end.
Definition scope l:=forall start stores state,
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) final stores ->
 C.state_at [::] final=Some state ->check (test l) choices tick state ->
 accounted l stores.
Lemma complete l start stores state:
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) final stores ->
 C.state_at [::] final=Some state ->check (test l) choices tick state ->
 (fields l stores <->accounted l stores).
Proof.
 move=> Init Log Root On.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst state.
 have Cold:=MemoryWidthOwner.warm _ _ _ _ _ _ Init Log.
 destruct stores as [|y more];first exact (False_rect _ (MemoryPayloadReplayEndpoint.quiet Snap l (proj1 Cold) On)).
 destruct more as [|z history];first exact (False_rect _ (MemoryPayloadReplayEndpoint.quiet Snap l (proj1 Cold) On)).
 destruct history as [|x past];first exact (False_rect _ (MemoryPayloadReplayEndpoint.quiet Snap l Cold On)).
 clear Cold.
 have [p2 [s1 [k [uv [Tail [U [Full Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [p1 [s0 [j [wv [LogX [W [S1 Mid]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [pre [prev [i [v [Old [X [S0 EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ LogX.
 subst y z x p2 p1.
 have Last:=view_root uv. rewrite (S.root Snap) in Last. have Eq:=Some_inj Last. subst st.
 rewrite (phase_last _ _ _ Full) in On.
 have Earlier:=Frames start _ _ _ Init Tail [::k] ltac:(by rewrite cats1 -Full).
 exact (sources v wv uv _ start (samples inputs) past Init Log Earlier l On).
Qed.
Theorem exact_scope l:CheckerRows.CheckerRows.property (test l) choices tick final <->scope l.
Proof.
 refine (iff_trans (MemoryPayloadReplayEndpoint.exact_scope _ _ _ Run Along l) _).
 split;move=> H start stores st Init Log Root On.
 - exact (proj1 (complete _ _ _ _ Init Log Root On) (H _ _ _ Init Log Root On)).
 exact (proj2 (complete _ _ _ _ Init Log Root On) (H _ _ _ Init Log Root On)).
Qed.
Theorem iff78:lo_assert_backend_wbu_checker_checker_assert_9_78 choices tick final <->scope Level2.
Proof. exact (exact_scope Level2). Qed.
Theorem iff79:lo_assert_backend_wbu_checker_checker_assert_8_79 choices tick final <->scope Level1.
Proof. exact (exact_scope Level1). Qed.
Theorem iff80:lo_assert_backend_wbu_checker_checker_assert_7_80 choices tick final <->scope Level0.
Proof. exact (exact_scope Level0). Qed.
End Run.
End RFJointWalkReplay.

Module RFJointPageAddressWord.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFJointPhysicalPayload
 LoRunPrefixSamples.LoRunPrefixSamples RFPortJointReportRows.RFJointReportRows MemoryPayloadEndpoint.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation bank:=MemoryLaneReports.MemoryLaneReports.bank.
Local Notation rowset:=MemoryPayloadAddress.rows.
Definition retired (rest:seq Store.t):=if rest is x::_ then RFJointPageRetire.word x else zeros 32.
Definition required load r s old rest:Prop:=
 let past:=old::rest in let inst:=retired rest in let va:=RFJointPageInstruction.address past inst r in
 if RFJointOffsetAddress.aligned (RFJointPageInstruction.base past inst) s r && MemoryPayloadContext.translating old past
 then (if RFJointPhysicalContext.successful s load old past
    then MemoryPayloadSuperpage.matches (MemoryPayloadResolved.height s past) (MemoryPayloadResolved.entry s past) va
    else MemoryPayloadAddress.report va=va)
 else MemoryCanonicalAddress39.canonical va.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Local Notation tick:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
Definition scope load:=forall start old rest st a r,
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) final (C.current_values st::old::rest) ->
 C.state_at [::] final=Some st ->reached (MemoryPayloadEndpoint.location load) choices tick st ->
 MemoryPayloadOrder.first (rowset load) (retired rest)=Some a ->
 List.In r (bank load) ->corresponds a r ->required load r (C.current_values st) old rest.
Lemma actual load start old rest st:
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) final (C.current_values st::old::rest) ->
 C.state_at [::] final=Some st ->reached (MemoryPayloadEndpoint.location load) choices tick st ->
 Store.acc 19145%num (C.current_values st)=retired rest.
Proof.
 move=> Init Log Root On.
 have [state [te Snap]]:=S.observed _ _ _ Run.
 rewrite (S.root Snap) in Root. have Eq:=Some_inj Root. subst st.
 have Check:CheckerRows.CheckerRows.enabled (MemoryWidthReference.check load) choices tick state.
 { destruct load;[exact (MemoryPayloadGate.address Snap true On)|exact (MemoryPayloadGate.address Snap false On)]. }
 have [Active Good]:=MemoryLaneReference.MemoryLaneReference.access Snap load
   (number (MemoryWidthReference.check load)) (MemoryWidthReference.reset load) ltac:(destruct load;exact Check).
 have Live:=negbTE Active.
 destruct rest as [|x past].
 - have Cold:=MemoryWidthOwner.warm _ _ _ _ _ _ Init Log.
   have E:=EventPortCommit.EventPortCommit.from_reference Snap Live.
   have Zero:is_zero (Store.acc 8990%num (C.current_values state))=true:=Cold _ (S.root Snap).
   rewrite E in Zero. discriminate Zero.
 have [r [M [Gate _]]]:=MemoryLaneReference.MemoryLaneReference.witness _ _ Good.
 have Mem:=N.all_list_member _ _ _ _ (MemoryLaneReference.MemoryLaneReference.membership load) M.
 have [Real _]:=MemoryLaneDecode.MemoryLaneDecode.unique Snap _ Mem (negbTE Gate).
 have Status:is_zero (Store.acc 75730%num (C.current_values state))=false.
 { case E:(is_zero _);last reflexivity. exfalso. exact (Real (MemoryPayloadRetire.failed Snap Live E)). }
 have [p2 [s1 [k [uv [Tail [U _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [p1 [s0 [j [wv [LogX [W _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [pre [prev [i [v [_ [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ LogX.
 rewrite U in Live Status |- *. rewrite X.
 by rewrite (MemoryPayloadRetire.actual v wv uv Live) /MemoryPayloadRetire.instruction Status.
Qed.
Theorem reduction load:RFJointPageOrder.scope choices inputs result load <->scope load.
Proof.
 split;move=> H start old rest st a r Init Log Root On Pick In Pair;
 have Word:=actual load _ _ _ _ Init Log Root On.
 - rewrite -Word in Pick. have E:=H _ _ _ _ _ _ Init Log Root On Pick In Pair.
   unfold RFJointPageInstruction.required in E. rewrite Word in E. exact E.
 rewrite Word in Pick. unfold RFJointPageInstruction.required. rewrite Word.
 exact (H _ _ _ _ _ _ Init Log Root On Pick In Pair).
Qed.
End Run.
End RFJointPageAddressWord.



Module RFJointMemoryConsumers.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone LoRunPrefixSamples.LoRunPrefixSamples
 RFJointIRQStrictTickets RFJointIRQWindow MemoryExceptionRunScope MemoryWidthSame.MemoryWidthInterval
 MemoryPayloadQueue MemoryPayloadEndpoint RFJointOriginalPayload.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation dec:=RFPortJointReportRows.RFJointReportRows.decode.
Local Notation bank:=MemoryLaneReports.MemoryLaneReports.bank.
Local Notation gate0:=MemoryDataAddressReference.MemoryDataAddressReference.decode.
Local Notation reg0:=MemoryDataAddressReference.MemoryDataAddressReference.operand.
Theorem previous choices inputs:
 CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (RFJointPrivilegeWindow.prior_request choices) <->
 CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (RFJointPageRetire.request choices).
Proof.
 exact (iff_trans (RFJointPagePending.equivalent choices inputs)
   (iff_trans (RFJointPageOpcode.equivalent choices inputs) (RFJointPageRetire.equivalent choices inputs))).
Qed.
Section Joint.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Front:ScopeIFUConflicts.avoided choices inputs.
Hypothesis Routes:PCShort.routes RFJointJumpBase.effects choices inputs.
Hypothesis Fields0:RFJointSelectedSources.fields choices inputs.
Let Fields:=proj1 (RFJointSelectedSources.inputs_iff choices inputs) Fields0.
Hypothesis Prior:CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (RFJointPageRetire.request choices).
Hypothesis Windows:RFJointCoverage.covers choices inputs RFJointCoverage.required.
Let Reads:=proj2 Fields.
Let Requests:=RFJointIRQWindow.restore_bases choices inputs result Run Along Front Routes (proj1 Fields)
 (proj2 (previous choices inputs) Prior) Reads Windows.
Let Regions:=RFJointIRQWindow.regions choices inputs result Run Along (proj1 Fields) Requests.
Let Commits:=RFJointIRQWindow.events choices inputs result Run Along Front Routes Regions Requests Reads Windows.
Let Cases:=cases_before choices inputs result Run Along Front Routes Regions (RFJointEventStall.strict _ _ Commits).
Let Tickets:=dispatch choices inputs result Run Along Front Routes Regions Commits Reads Windows.
Let Frames:=PCStrict.history RFJointJumpBase.effects RFJointJumpBase.valid choices inputs result
   Run Along Front Cases Tickets.
Let Packets:=RFJointIRQOutcome.Packets choices inputs result Run Along Front Routes Regions Commits Reads Windows.
Local Notation tick:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
Lemma covered load:supported load choices inputs result.
Proof.
 move=> start stores state Init Log Root On.
 destruct stores as [|y [|w [|x past]]];try exact Logic.I.
 exact (MemoryEventWindow.MemoryEventWindow.no_overlap choices inputs result Run load
    (CSRPortEventRequests.CSRPortEventRequests.derive _ _ Packets)
    start (y::w::x::past) state Init Log Root On).
Qed.
Theorem width_ticket:MemoryWidthCommit.requests true choices inputs result.
Proof.
 apply (MemoryWidthLoad.requests85 _ _ _ Run Along).
 move=> start state y w x past Init Log Root On. exact Packets.
Qed.
Theorem store_ticket:MemoryWidthCommit.requests false choices inputs result.
Proof.
 apply (MemoryStoreRetirement.requests82 _ _ _ Run Along).
 move=> start state y w x past Init Log Root On. exact Packets.
Qed.
Theorem endpoints:RFJointOriginalMemory.endpoints choices inputs result.
Proof.
 exact (conj (RFJointIRQStrictTickets.joint choices inputs result Run Along Front Routes Regions Commits Reads Windows)
    (conj (MemoryWidthCommit.assertion82 _ _ _ Run Along store_ticket)
     (conj (MemoryWidthCommit.assertion85 _ _ _ Run Along width_ticket)
       (conj (assertion84 _ _ _ Run (covered false)) (assertion87 _ _ _ Run (covered true)))))).
Qed.
Lemma queue read:MemoryWidthOwner.slot choices inputs read result.
Proof.
 have Align:MemoryWidthCommit.requests read choices inputs result.
 { destruct read;[exact width_ticket|exact store_ticket]. }
 move=> start st u w x past Init Log Root On.
 have [Pre Ret]:=Align _ _ _ _ _ _ Init Log Root On.
 have Clear:=MemoryWidthCommit.clear choices inputs Along start Init.
 have Actual:=MemoryWidthPhase.past_transfer choices inputs result start Run Init Along
   (RFJointExitProtocol.contract choices inputs start Init Along) Clear
   read _ _ [::] _ _ _ _ ltac:(by rewrite cats0) Log Pre Ret.
 have [Busy Rec]:=MemoryWidthCommit.logged_schedule read _ _ _ _ _ _ _ _ _ Init Log Actual.
 exact (MemoryWidthHold.resident_request choices inputs start Init Along Clear read _ _ _ _ _ _ [::]
   Log ltac:(by rewrite cats0) Busy Rec).
Qed.
Local Notation addressing:=(RFJointOriginalPayload.addressing choices inputs result).
Local Notation passed:=(RFJointOriginalPayload.passed choices inputs result).
Import CheckerWiring CheckerRoutes.
Lemma observed_or f:
 (match f with StoreValue=>True|_=>addressing (direction f) \/ passed (direction f) end) ->
 evidence choices inputs result f.
Proof.
 move=> Physical start st y w x past a Init Log Root Check Pick In On Word.
 have [st0 [te Snap]]:=S.observed _ _ _ Run.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst st.
 have Width:=reached_on Snap _ Check.
 have [Live _]:=MemoryLaneReference.MemoryLaneReference.access Snap (direction f)
   (number (MemoryWidthReference.check (direction f))) (MemoryWidthReference.reset (direction f))
   ltac:(destruct f;exact Width).
 have [q [Owned Held]]:=queue _ _ _ _ _ _ _ Init Log (S.root Snap) Width.
 have [Member Sent]:=MemoryWidthOwner.located _ _ _ Owned.
 have [p [t [previous [Trace LSU]]]]:=MemoryWidthOwner.source choices inputs Along
   _ _ _ _ _ Init Log [::] ltac:(by rewrite cats0) Member Sent.
 have [p2 [s1 [k [uv [Tail [U [Full Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [p1 [s0 [j [wv [LogX [W [S1 _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [pre [prev [i [v [Old [X [S0 _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ LogX.
 have Unit:=Logic.eq_trans (unit_tag _ _ _ _ _ Held _ _ LogX) LSU.
 have Last:=view_root uv. rewrite (S.root Snap) in Last.
 have Ended:lane_store uv=C.current_values st0 by rewrite /lane_store (Some_inj Last).
 have Hit:ForwardNodes.CSRRead.enabled (lane_store uv) 11610%num=true by rewrite Ended.
 have Earlier:=Frames start p2 s1 _ Init Tail [::k] ltac:(by rewrite cats1 -Full).
 have [r [Rr [D B]]]:=RFJointFaultAddress.covered_row _ _ (N.all_list_member _ _ _ _ (RFJointFaultAddress.report _) In).
 have Key:=N.all_list_member _ _ _ _ (MemoryLaneReference.MemoryLaneReference.membership _) Rr.
 rewrite D in Key.
 have Ali:=N.all_list_member _ _ _ _ (RFJointDataBase.aliases _) Rr.
 have Lane:List.In a RFJointDataBase.rows.
 { unfold RFJointDataBase.rows. apply List.in_or_app. destruct f;[by right|by left|by left]. }
 have [Ty _]:=RFJointDataBase.lanes Snap _ Lane.
 unfold RFJointDataBase.alias in Ali. rewrite B in Ali.
 have [AliasType [word [AliasEval Val]]]:=S.nodes Snap _ _ (ForwardNodes.ForwardNodes.find_member _ Ali).
 change (Some (Store.acc (RFJointDataBase.input_node (RFJointDataBase.port r)) (C.current_values st0))=Some word) in AliasEval.
 have I:=Some_inj AliasEval. subst word.
 have Operand:Store.acc (reg0 a) (C.current_values st0)=RFJointDataBase.base (C.current_values st0) r.
 { by rewrite Val -AliasType Ty. }
 have Seq:samples inputs=p1++[::j;k] by rewrite Full S1 -!cats1 -catA.
 have Hist:=MemoryPayloadHeld.actual _ _ _ Init Along _ _ _ Held _ _ LogX _ Seq.
 have Out:=MemoryPayloadQueue.selected choices _ start Init f _ _ _ _ uv _ q Tail Eval
    ltac:(by rewrite -U).
 rewrite Ended in Out.
 subst p2 p1 y w x.
 have [Sources [Offset Data]]:=RFJointMemoryInputs.actual v wv uv _ start _ past _ Init Log Earlier Hit
    Unit Word Key On pre Old LogX.
 have Reg:=Sources _ r Rr D.
 have PriorValues:=RFJointDataBase.old_values RFJointJumpBase.effects RFJointJumpBase.valid
   choices _ start _ _ _ _ Init Log Earlier r.
 have Addr:address_inputs a (lane_store uv) (lane_store v).
 { split;last exact Offset.
   change (Store.acc 8356%num (lane_store v)=Store.acc (reg0 a) (lane_store uv)).
   by rewrite Reg -PriorValues Ended Operand. }
 rewrite Ended in Pick Addr.
 destruct f.
 - split;first by rewrite Ended.
   rewrite Ended. exact (RFJointOriginalPayload.justified choices inputs result Snap true _ _ _ Physical Check Pick (negbTE Live) Out Hist Addr).
 - split;first by rewrite Ended.
   rewrite Ended. exact (RFJointOriginalPayload.justified choices inputs result Snap false _ _ _ Physical Check Pick (negbTE Live) Out Hist Addr).
 exact (Data _ Rr D).
Qed.
Lemma observed f:
 (match f with StoreValue=>True|_=>addressing (direction f) end) ->
 evidence choices inputs result f.
Proof.
 move=> Physical. apply observed_or. destruct f;[by left|by left|exact I].
Qed.
Theorem value81:
 lo_assert_backend_wbu_checker_checker_assert_6_81 choices tick final.
Proof.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 exact (MemoryPayloadEndpoint.data _ _ _ Run Along Snap (queue false) (observed StoreValue I)).
Qed.
Theorem addresses read:addressing read ->
 property (CheckerWiring.target (MemoryPayloadEndpoint.channel read)) choices tick final.
Proof.
 move=> Same. have [st [te Snap]]:=S.observed _ _ _ Run.
 apply (MemoryPayloadEndpoint.address _ _ _ Run Along Snap read (queue read)).
 apply observed. by destruct read.
Qed.
Theorem addresses_iff read: passed read <-> addressing read.
Proof.
 split;last exact (addresses read).
 move=> Raw st a Root On Pick.
 have [st0 [te Snap]]:=S.observed _ _ _ Run.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst st.
 have Evi:evidence choices inputs result (location read).
 { apply observed_or. destruct read;by right. }
 have Slot:MemoryWidthOwner.slot choices inputs (direction (location read)) result
   by destruct read;apply queue.
 have [_ [r [x [q [a0 [b0 [Hit [_ [_ [_ [_ Confirm]]]]]]]]]]]:=
    MemoryPayloadEndpoint.observe _ _ _ Run Along Snap (location read) Slot Evi On.
 have Sel:MemoryPayloadAddress.first_hit (MemoryPayloadAddress.rows read) (C.current_values st0)=Some r
    by destruct read;exact Hit.
 rewrite Pick in Sel. have SameRow:=Some_inj Sel. subst r.
 destruct read;exact (proj2 Confirm).
Qed.

Theorem reduction read:passed read <-> RFJointPageAddressWord.scope choices inputs result read.
Proof.
 exact (iff_trans (addresses_iff read)
  (iff_trans (RFJointPhysicalPayload.reduction choices inputs result Run read)
   (iff_trans (RFJointPhysicalObserved.reduction choices inputs result Run Frames read)
    (iff_trans (RFJointPhysicalContext.reduction choices inputs result Run read)
     (iff_trans (RFJointPageInstruction.reduction choices inputs result Run read)
      (iff_trans (RFJointPageOrder.reduction choices inputs result Run read) (RFJointPageAddressWord.reduction choices inputs result Run read))))))).
Qed.
Theorem iff83:
 lo_assert_backend_wbu_checker_checker_assert_4_83 choices tick final <->
 RFJointPageAddressWord.scope choices inputs result false.
Proof. exact (reduction false). Qed.
Theorem iff86:
 lo_assert_backend_wbu_checker_checker_assert_1_86 choices tick final <->
 RFJointPageAddressWord.scope choices inputs result true.
Proof. exact (reduction true). Qed.
Theorem iff78:lo_assert_backend_wbu_checker_checker_assert_9_78 choices tick final <->
 RFJointWalkReplay.scope choices inputs result TLBAddressQueueMemory.TLBAddressQueueMemory.Level2.
Proof. exact (RFJointWalkReplay.iff78 _ _ _ Run Along Frames). Qed.
Theorem iff79:lo_assert_backend_wbu_checker_checker_assert_8_79 choices tick final <->
 RFJointWalkReplay.scope choices inputs result TLBAddressQueueMemory.TLBAddressQueueMemory.Level1.
Proof. exact (RFJointWalkReplay.iff79 _ _ _ Run Along Frames). Qed.
Theorem iff80:lo_assert_backend_wbu_checker_checker_assert_7_80 choices tick final <->
 RFJointWalkReplay.scope choices inputs result TLBAddressQueueMemory.TLBAddressQueueMemory.Level0.
Proof. exact (RFJointWalkReplay.iff80 _ _ _ Run Along Frames). Qed.
Import ProtocolRun MemoryEventActual.MemoryEventActual CSRPortData.CSRPortData.
Theorem assertion7:
 lo_assert_backend_wbu_checker_checker_assert_80_7 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 apply (from_sources Snap route_event_exceptionPC ltac:(right;by left)).
 move=> On.
 have [actual [stores [Root [[start [Init Log]] _]]]]:=RFObservation.generated_observation _ _ _ Run.
 have Equal:=RFJointEventValid.agreement choices inputs result Packets start stores st te Init Log Snap.
 have [Depth [Live [Ref Trap]]]:=RFJointEventAddress.triggered _ _ _ _ _ Snap event_exceptionPC 9950%num start stores Logic.eq_refl On Init Log Equal.
 destruct stores as [|y [|w [|x past]]];try discriminate Depth.
 have [p [prev [i [s0 [j [s1 [k [v [wv [uv H]]]]]]]]]]:=
    RFJointThree.window choices inputs start (samples inputs) _ y w x past [::] ltac:(by rewrite cats0) Log.
 have [X [W [U [Split [Trace [EX [Mid [WB Tail]]]]]]]]:=H.
 have Last:=view_root uv. rewrite (S.root Snap) in Last.
 have Ended:lane_store uv=C.current_values st by rewrite /lane_store (Some_inj Last).
 have Match:is_zero (Store.acc 11610%num (lane_store uv))=false by rewrite Ended.
 have Short:samples inputs=cat (rcons (rcons p i) j) [::k] by rewrite Split !cat_rcons.
 have Earlier:=PCStrict.history RFJointJumpBase.effects RFJointJumpBase.valid choices inputs result
    Run Along Front Cases Tickets start _ s1 _ Init Tail _ Short.
 rewrite U X W in Log. rewrite X W in Earlier.
 have Order:=PCStrict.prior RFJointJumpBase.effects RFJointJumpBase.valid choices inputs result
   Run Along Front Cases start _ _ _ _ _ [::] Init ltac:(by rewrite cats0) Log Earlier (or_intror (negbT Match)).
 have [PC _]:=CSRPortPCResolvedViews.CSRPortPCResolvedViews.aligned _ _ _ _ _ _ _ Log Order.
 rewrite /CSRPortPCResolved.CSRPortPCResolved.head
    (CSRPortPCResolvedViews.CSRPortPCResolvedViews.back v wv uv Match) in PC.
 have Port:=path_value (RFStorage.snapshot v) _ _ _ _ RFPortJointPC.RFJointPC.ex_path.
 have DUT:=EventPortDelay.EventPortDelay.pc v wv uv.
 unfold lane_store in PC,DUT. rewrite Port in PC.
 have Value:Store.acc 76614%num (lane_store uv)=Store.acc 19147%num (lane_store uv)
    :=Logic.eq_trans DUT (Logic.eq_sym PC).
 rewrite Ended in Value.
 change (C.fit (Fuint 64) (Store.acc 76614%num (C.current_values st))=
   C.fit (Fuint 64) (Store.acc 13843%num (C.current_values st))).
 by rewrite Value (ReferenceEventPayload.ReferenceEventPayload.pc_when_valid Snap Ref)
    (path_value Snap _ _ _ _ RFPortJointPC.RFJointPC.ref_path)
    (path_value Snap _ _ _ _ PCPortReference.PCPortReference.arch_chain) !fit_idempotent.
Qed.

Definition targets:=
 RFJointCSRFinal.registers choices inputs result /\
 RFJointOriginalMemory.endpoints choices inputs result /\
 lo_assert_backend_wbu_checker_checker_assert_81_6 choices tick final /\
 lo_assert_backend_wbu_checker_checker_assert_80_7 choices tick final /\
 lo_assert_backend_wbu_checker_checker_assert_79_8 choices tick final /\
 lo_assert_backend_wbu_checker_checker_assert_77_10 choices tick final /\
 lo_assert_backend_wbu_checker_checker_assert_9_78 choices tick final /\
 lo_assert_backend_wbu_checker_checker_assert_8_79 choices tick final /\
 lo_assert_backend_wbu_checker_checker_assert_7_80 choices tick final /\
 lo_assert_backend_wbu_checker_checker_assert_6_81 choices tick final /\
 lo_assert_backend_wbu_checker_checker_assert_4_83 choices tick final /\
 lo_assert_backend_wbu_checker_checker_assert_1_86 choices tick final.
Definition remaining:=
 RFJointSelectedSources.outputs choices inputs result /\
 RFJointWalkReplay.scope choices inputs result TLBAddressQueueMemory.TLBAddressQueueMemory.Level2 /\
 RFJointWalkReplay.scope choices inputs result TLBAddressQueueMemory.TLBAddressQueueMemory.Level1 /\
 RFJointWalkReplay.scope choices inputs result TLBAddressQueueMemory.TLBAddressQueueMemory.Level0 /\
 RFJointPageAddressWord.scope choices inputs result false /\
 RFJointPageAddressWord.scope choices inputs result true.
Theorem joint:targets <-> remaining.
Proof.
 have Rows:=iff_trans (RFJointIRQOutcome.exact_registers choices inputs result Run Along Front Routes Regions Commits Reads Windows)
    (RFJointSelectedSources.outputs_iff choices inputs result).
 split.
 - move=> [R [_ [_ [_ [_ [_ [A [B [D [_ [S L]]]]]]]]]]].
   exact (conj (proj1 Rows R) (conj (proj1 iff78 A) (conj (proj1 iff79 B)
    (conj (proj1 iff80 D) (conj (proj1 iff83 S) (proj1 iff86 L)))))).
 move=> [R [A [B [D [S L]]]]].
 split;first exact (proj2 Rows R).
 split;first exact endpoints.
 split;first exact (RFJointEventInstruction.with_packets _ _ _ Run Packets).
 split;first exact assertion7.
 split;first exact (RFJointEventCause.with_packets _ _ _ Run Packets).
 split;first exact (RFJointEventValid.assertion10 _ _ _ Run Packets).
 split;first exact (proj2 iff78 A).
 split;first exact (proj2 iff79 B).
 split;first exact (proj2 iff80 D).
 split;first exact value81.
 exact (conj (proj2 iff83 S) (proj2 iff86 L)).
Qed.

End Joint.
End RFJointMemoryConsumers.

Definition joint_consumer_audit :=
 (@RFJointMemoryConsumers.previous,
  @RFJointMemoryConsumers.endpoints,
  @RFJointMemoryConsumers.value81,
  @RFJointMemoryConsumers.iff83,
  @RFJointMemoryConsumers.iff86,
  @RFJointMemoryConsumers.iff78,
  @RFJointMemoryConsumers.iff79,
  @RFJointMemoryConsumers.iff80,
  @RFJointWalkReplay.sources,
  @RFJointWalkReplay.exact_scope,
  @RFJointMemoryConsumers.assertion7,
  @RFJointMemoryConsumers.joint).
Print Assumptions joint_consumer_audit.
