From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoRunPrefixSamples MscratchWriteOwnerZero.
From NutProof Require Import LoRootInstances.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot TLBExecution
 RFPortObservation RFPortJointWindow CheckerWiring CheckerRoutes MemoryDataSizes MemoryLaneReference
 CSRPortResetWarm CSRPortResetFacts EventPortCommit CSRPortIssueCapture CSRPortIssueRegisters
 MemoryDataRequest MemoryWidthOwner MemoryWidthReference MemoryWidthSame MemoryWidthEX MemoryDataBypass
 MemoryDataAddressReference MemoryDataQueueDataReference MemoryDataQueueDataChecker
 MemoryDataQueueDataCapture MemoryDataQueueDataFormat MemoryPayloadGate MemoryPayloadHeld
 MemoryPayloadQueue MemoryPayloadAddress MemoryPayloadDecode MemoryPayloadOrigin.
From NutFixed Require Import MemoryPayloadAddressCheck MemoryPayloadDataCheck MemoryDataQueueDataMask.
From NutFixed Require Import MemoryPayloadField MemoryPayloadReport MemoryPayloadBytes MemoryPayloadRow
 MemoryPayloadSizeMask MemoryPayloadOrder MemoryPayloadSizeEndpoint.
Module MemoryPayloadReplayFields.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone MemoryPayloadQueue MemoryPayloadField.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table TE.vtyp R.eval_module.
Local Notation test:=MemoryWidthReference.check.
Local Notation bank:=MemoryPayloadAddress.rows.
Local Notation first:=MemoryPayloadOrder.first.
Local Notation inst:=MemoryPayloadSizeMask.word.
Local Notation kind:=MemoryPayloadSizeMask.first.
Local Notation bits_of:=MemoryPayloadDecode.bits_of.
Local Notation quiet:=MemoryPayloadSizeEndpoint.quiet.
Local Notation phase_last:=MemoryPayloadSizeEndpoint.phase_last.
Local Notation lane_type:=MemoryDataAddressReference.MemoryDataAddressReference.lane.
Definition sent f stores:=odflt (zeros 64) (MemoryPayloadBytes.observed f stores).
Definition reference:=lane_type->Store.t->seq Store.t->bits.
Definition fallback:reference:=fun r s _=>MemoryPayloadAddress.chosen r s.
Definition mismatch (address:reference) f stores:bool:=
 match stores with
 |y::z::x::past=>
   match first (bank (direction f)) (inst x),kind (MemoryWidthReference.opcode (direction f)) (inst x) with
   |Some r, Some k=>
     if f is StoreValue then low (bits_of k) (sent f stores) != low (bits_of k) (source_data r y)
     else C.fit (Fuint 64) (sent f stores) != address r y (z::x::past)
   |_,_=>false end
 |_=>false end.
Lemma agree (a b:bits):a=b <->(a!=b)=false.
Proof.
 split;first by move=> ->;rewrite eqxx.
 move=> E. case K:(a==b) in E;[exact (eqP K)|discriminate E].
Qed.
Lemma payload f packet:MemoryPayloadReport.payload f packet=odflt (zeros 64) (option_map (MemoryPayloadQueue.source f) packet).
Proof. by destruct packet. Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Local Notation tick:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
Definition failure address f:=exists state stores,
 C.state_at [::] final=Some state /\ RFObservation.actual_log choices inputs result stores /\
 reached f choices tick state /\ mismatch address f stores=true.
Variable address:reference.
Hypothesis Link:forall st te (snap:S.snapshot choices tick final st te) initial xs past r,
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial xs final (C.current_values st::past) ->
 List.In r (MemoryDataAddressReference.MemoryDataAddressReference.st++MemoryDataAddressReference.MemoryDataAddressReference.ld) ->
 MemoryPayloadAddress.chosen r (C.current_values st)=address r (C.current_values st) past.
Lemma reduce f initial stores state:
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) final stores ->
 C.state_at [::] final=Some state ->reached f choices tick state ->
 (field f choices tick final <->mismatch address f stores=false).
Proof.
 move=> Init Log Root On.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst state.
 have Gate:=MemoryPayloadField.gate Snap f On.
 have [a [b [Chosen _]]]:=MemoryWidthReference.expected Snap (direction f) Gate.
 have [r [Pick [In _]]]:=MemoryPayloadDecode.winner _ _ _ _ (MemoryPayloadDecode.addresses (direction f)) Chosen.
 have Member:List.In r (MemoryDataAddressReference.MemoryDataAddressReference.st++MemoryDataAddressReference.MemoryDataAddressReference.ld).
 { apply List.in_or_app. destruct f;[right|left|left];exact In. }
 have [_ [_ Answer]]:=MemoryPayloadBytes.actual f choices inputs initial Init Along _ _ _ Log [::] ltac:(by rewrite cats0).
 have Cold:=MemoryWidthOwner.warm _ _ _ _ _ _ Init Log.
 destruct stores as [|y more];first exact (False_rect _ (quiet Snap _ (proj1 Cold) Gate)).
 destruct more as [|z history];first exact (False_rect _ (quiet Snap _ (proj1 Cold) Gate)).
 destruct history as [|x past];first exact (False_rect _ (quiet Snap _ Cold Gate)).
 clear Cold.
 have [p2 [s1 [k [uv [Tail [U [Full Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [p1 [s0 [j [wv [LogX [W [S1 Mid]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [pre [prev [i [v [Old [X [S0 EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ LogX.
 subst y z x p2 p1.
 have Last:=view_root uv. rewrite (S.root Snap) in Last. have Eq:=Some_inj Last. subst st.
 have Address:=Link _ _ Snap _ _ _ r Init Log Member.
 have Value:=MemoryPayloadReport.selected choices _ initial Init f _ _ _ _ uv _ Tail Eval.
 have Width:size (MemoryPayloadReport.payload f (MemoryWidthOwner.owner (direction f) (lane_store uv::lane_store wv::lane_store v::past))) = 64.
 { rewrite -(MemoryPayloadReport.fixed f _) fit_uint_low size_low. reflexivity. }
 rewrite payload Answer in Value Width.
 refine (iff_trans (MemoryPayloadField.exact_field Snap f r a b _ On Pick Chosen Value Width) _).
 unfold width_on in Gate. rewrite (phase_last _ _ _ Full) in Gate.
 have P:=MemoryPayloadRow.actual v wv uv (direction f) Gate.
 have D:=MemoryPayloadSizeMask.actual v wv uv (direction f) Gate.
 change (MemoryPayloadAddress.first_hit (bank (direction f)) (lane_store uv)=Some r) in Pick.
 change (MemoryDataSizes.MemoryDataSizes.selected (MemoryWidthReference.opcode (direction f)) (lane_store uv)=
   Some (MemoryDataSizes.MemoryDataSizes.tag a b)) in Chosen.
 rewrite P in Pick. rewrite D in Chosen.
 cbn [mismatch]. rewrite Pick Chosen /agrees Address.
 destruct f;[exact (agree _ _)|exact (agree _ _)|destruct a,b;exact (agree _ _)].
Qed.
Theorem exact_failure f:field f choices tick final <-> ~ failure address f.
Proof.
 split.
 - move=> H [state [stores [Root [[initial [Init Log]] [On Diff]]]]].
   have E:=proj1 (reduce _ _ _ _ Init Log Root On) H.
   by rewrite E in Diff.
 move=> NoneSeen.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 apply (MemoryPayloadField.gated Snap f). move=> On.
 have [state [stores [Root [[initial [Init Log]] _]]]]:=RFObservation.generated_observation _ _ _ Run.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst state.
 apply (proj2 (reduce _ _ _ _ Init Log (S.root Snap) On)).
 case Diff:(mismatch address f stores);last reflexivity.
 exfalso. apply NoneSeen. exists st,stores.
 exact (conj (S.root Snap) (conj (ex_intro _ initial (conj Init Log)) (conj On Diff))).
Qed.
End Run.
Theorem iff81 choices inputs result:
 generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_6_81 choices (R.observation_phase inputs) (C.final_state result) <->
  ~ failure choices inputs result fallback StoreValue).
Proof. move=> Run Along. exact (exact_failure _ _ _ Run Along fallback (fun _ _ _ _ _ _ _ _ _ _=>Logic.eq_refl) StoreValue). Qed.
Print Assumptions iff81.
Print Assumptions exact_failure.
End MemoryPayloadReplayFields.
