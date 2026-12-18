From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoRunPrefixSamples MscratchWriteOwnerZero.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot TLBExecution
 EventPortCommit CheckerWiring MemoryLaneReference CSRPortResetFacts CSRPortResetWarm
 RFPortObservation ForwardNodes MemoryDataQueuePorts MemoryWidthQueue MemoryWidthHistory
 MemoryWidthSignal MemoryWidthMatch MemoryWidthLaunch MemoryWidthSame MemoryWidthEX MemoryWidthScope MemoryWidthReference MemoryDataSizes.
From NutFixed Require Import RFPortJointWindow MemoryPayloadSizeTrace MemoryPayloadSizeMask MemoryWidthOwner.
Module MemoryPayloadSizeEndpoint.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone LoRunPrefixSamples.LoRunPrefixSamples
 MemoryDataSizes.MemoryDataSizes.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation code:=MemoryWidthEX.code.
Local Notation test:=MemoryWidthReference.check.
Local Notation bank:=MemoryWidthReference.opcode.
Local Notation kind_bits:=MemoryPayloadSizeMask.size_bits.
Local Notation seen:=MemoryPayloadSizeTrace.observed.
Local Notation wanted:=MemoryPayloadSizeMask.width.
Local Notation owner:=MemoryWidthOwner.owner.
Local Notation instruction:=MemoryWidthOwner.instruction.
Local Notation gate:=CheckerRows.CheckerRows.enabled.
Lemma encode load stores state a b:
 selected (bank load) (C.current_values state)=Some (tag a b) ->
 (instruction load stores state <->option_map code (owner load stores)=Some (kind_bits (tag a b))).
Proof.
 move=> Pick. split.
 - move=> [x [Own [c [d [Choice H]]]]]. rewrite Pick in Choice.
   have K:=Some_inj Choice. rewrite Own K. cbn [option_map]. by rewrite H;destruct c,d.
 case E:(owner load stores)=>[x|];last discriminate.
 move=> Hit. have Eq:=Some_inj Hit.
 exists x. split;first (first [reflexivity|exact E]). exists a,b. split;first exact Pick.
 by destruct a,b;exact Eq.
Qed.
Lemma quiet {choices phase states st te}(snap:S.snapshot choices phase states st te) load:
 CSRPortResetWarm.CSRPortResetWarm.idle states -> gate (test load) choices phase st ->False.
Proof.
 move=> Idle On.
 have Zero:=CSRPortResetFacts.CSRPortResetFacts.rooted snap (Idle st (S.root snap)).
 have [Live _]:=MemoryLaneReference.access snap load (number (test load))
     (MemoryWidthReference.reset load) ltac:(destruct load;exact On).
 change (~~is_zero (Store.acc 11610%num (C.current_values st))=true) in Live.
 rewrite (CheckerWiring.path_value snap _ _ _ _ EventPortCommit.EventPortCommit.ref_valid)
    (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ Zero) in Live. discriminate Live.
Qed.
Lemma phase_last inputs prefix sample:samples inputs=rcons prefix sample ->
 R.observation_phase inputs=F.Cycle (size prefix).
Proof.
 move=> Hist. have Count:size (samples inputs)=R.input_count inputs by rewrite /samples size_map size_iota.
 unfold R.observation_phase. rewrite -Count Hist size_rcons. reflexivity.
Qed.
Lemma agree (a b:option bits):a=b <->(a!=b)=false.
Proof.
 split;first by move=> ->;rewrite eqxx.
 move=> E. case K:(a==b) in E;[exact (eqP K)|discriminate E].
Qed.
Definition mismatch load stores:bool:=
 match stores with
 |_::_::x::_=>seen load stores != wanted load x
 |_=>false end.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Local Notation tick:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
Definition failure load:=exists state stores,
 C.state_at [::] final=Some state /\ RFObservation.actual_log choices inputs result stores /\
 gate (test load) choices tick state /\ mismatch load stores=true.
Lemma reduce load initial stores state:
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) final stores ->
 C.state_at [::] final=Some state ->gate (test load) choices tick state ->
 (instruction load stores state <->mismatch load stores=false).
Proof.
 move=> Init Log Root On.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst state.
 have [a [b [Chosen _]]]:=MemoryWidthReference.expected Snap load On.
 have [_ [_ Answer]]:=MemoryPayloadSizeTrace.actual choices inputs initial Init Along load _ _ _ Log [::] ltac:(by rewrite cats0).
 refine (iff_trans (encode load stores st a b Chosen) _). rewrite Answer.
 have Cold:=MemoryWidthOwner.warm _ _ _ _ _ _ Init Log.
 destruct stores as [|y more];first exact (False_rect _ (quiet Snap load (proj1 Cold) On)).
 destruct more as [|z history];first exact (False_rect _ (quiet Snap load (proj1 Cold) On)).
 destruct history as [|x past];first exact (False_rect _ (quiet Snap load Cold On)).
 clear Cold.
 have [p2 [s1 [k [uv [Tail [U [Full Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [p1 [s0 [j [wv [LogX [W [S1 Mid]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [pre [prev [i [v [Old [X [S0 EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ LogX.
 subst y z x p2 p1.
 have Last:=view_root uv. rewrite (S.root Snap) in Last. have Eq:=Some_inj Last. subst st.
 rewrite (phase_last _ _ _ Full) in On.
 have Expected:wanted load (lane_store v)=Some (kind_bits (tag a b)).
 { rewrite /MemoryPayloadSizeMask.width -(MemoryPayloadSizeMask.actual v wv uv load On).
   exact (f_equal (option_map kind_bits) Chosen). }
 cbn [mismatch]. rewrite Expected.
 exact (agree _ _).
Qed.
Theorem exact_failure load:CheckerRows.CheckerRows.property (test load) choices tick final <-> ~failure load.
Proof.
 refine (iff_trans (MemoryWidthOwner.exact_instructions choices inputs Along result Run load) _).
 split.
 - move=> H [state [stores [Root [[initial [Init Log]] [On Diff]]]]].
   have E:=proj1 (reduce _ _ _ _ Init Log Root On) (H _ _ _ Init Log Root On).
   by rewrite E in Diff.
 move=> NoneSeen initial stores state Init Log Root On.
 apply (proj2 (reduce _ _ _ _ Init Log Root On)).
 case Diff:(mismatch load stores);last reflexivity.
 exfalso. apply NoneSeen. exists state,stores.
 exact (conj Root (conj (ex_intro _ initial (conj Init Log)) (conj On Diff))).
Qed.
Theorem iff82:lo_assert_backend_wbu_checker_checker_assert_5_82 choices tick final <-> ~failure false.
Proof. exact (exact_failure false). Qed.
Theorem iff85:lo_assert_backend_wbu_checker_checker_assert_2_85 choices tick final <-> ~failure true.
Proof. exact (exact_failure true). Qed.
End Run.
Print Assumptions iff82.
Print Assumptions iff85.
End MemoryPayloadSizeEndpoint.
