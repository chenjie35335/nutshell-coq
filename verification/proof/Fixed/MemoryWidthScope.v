From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoRunPrefixSamples MscratchWriteOwnerZero.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot TLBExecution
 RFPortObservation ActualEdgeSnapshot CheckerWiring CheckerRoutes MemoryDataSizes MemoryLaneReference
 CSRPortResetWarm CSRPortResetFacts EventPortCommit MemoryWidthCode MemoryWidthQueue MemoryWidthReference.
Module MemoryWidthScope.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone MemoryWidthCode MemoryWidthQueue
 MemoryDataSizes.MemoryDataSizes MemoryWidthReference LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition compatible read stores state:=
 exists a b,selected (opcode read) (C.current_values state)=Some (tag a b) /\
 MemoryWidthQueue.observed read stores=[::a;b;false].
Definition supported read choices inputs result:=
 forall start stores state, ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 enabled (check read) choices (R.observation_phase inputs) state ->
 compatible read stores state.
Lemma size_iff bs a b:
 C.fit (Fuint 7) (extract_size bs)=encoded a b <-> bs=[::a;b;false].
Proof.
 split;last by move=> ->;destruct a,b.
 case:bs=>[|i [|j [|k [|r t]]]];destruct a,b;try discriminate.
 all:destruct i,j,k;try discriminate;reflexivity.
Qed.
Lemma inject_tag a b c d:
 Some (tag a b)=Some (tag c d) -> [::c;d;false]=[::a;b;false].
Proof. destruct a,b,c,d;move=> Eq;try discriminate Eq;reflexivity. Qed.
Section Actual.
Variables (choices:F.invalid_choices) (init:C.sample) (start:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start.
Lemma value xs states stores read:RFObservation.logged choices start xs states stores ->
 forall phase state te,S.snapshot choices phase states state te ->
 enabled (check read) choices phase state ->
 Store.acc (left_source (channel read)) (C.current_values state)=extract_size (MemoryWidthQueue.observed read stores).
Proof.
 move=> Log. destruct Log as [|p prev past i final st Before Eval Root];move=> phase state te Snap On.
 - exfalso. have Z:=proj1 (CSRPortResetWarm.CSRPortResetWarm.startup _ _ _ Init) state (S.root Snap).
   have Zero:=CSRPortResetFacts.CSRPortResetFacts.rooted Snap Z.
   have [Live _]:=MemoryLaneReference.access Snap read (number (check read)) (reset read) ltac:(destruct read;exact On).
   change (~~is_zero (Store.acc 11610%num (C.current_values state))=true) in Live.
   rewrite (path_value Snap _ _ _ _ EventPortCommit.EventPortCommit.ref_valid)
     (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ Zero) in Live. discriminate Live.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 have At:=S.root Snap. rewrite (view_root v) in At,Root.
 have E:=Some_inj At. have G:=Some_inj Root. subst state st.
 have V:=MemoryWidthQueue.selected choices init start Init read _ _ _ _ v _ Before Eval.
 destruct read;exact V.
Qed.
End Actual.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Theorem run_iff read:
 property (check read) choices (R.observation_phase inputs) (C.final_state result) <->
 supported read choices inputs result.
Proof.
 have [state [te Snap]]:=S.observed _ _ _ Run.
 rewrite (exact_size Snap read). split.
 - move=> H start stores st Init Log Root On.
   rewrite (S.root Snap) in Root. have E:=Some_inj Root. subst st.
   have [a [b [D _]]]:=expected Snap read On.
   have Eq:=H On a b D.
   rewrite (value _ _ _ Init _ _ _ read Log _ _ _ Snap On) in Eq.
   exists a,b. exact (conj D (proj1 (size_iff _ _ _) Eq)).
 move=> Scope On a b D.
 have [_ [stores [_ [[start [Init Log]] _]]]]:=RFObservation.generated_observation _ _ _ Run.
 have [c [d [Code Bits]]]:=Scope _ _ _ Init Log (S.root Snap) On.
 rewrite (value _ _ _ Init _ _ _ read Log _ _ _ Snap On).
 apply (proj2 (size_iff _ _ _)). rewrite Bits. rewrite D in Code.
 exact (inject_tag a b c d Code).
Qed.
Theorem assert82_iff:
 lo_assert_backend_wbu_checker_checker_assert_5_82 choices (R.observation_phase inputs) (C.final_state result)
 <-> supported false choices inputs result.
Proof. exact (run_iff false). Qed.
Theorem assert85_iff:
 lo_assert_backend_wbu_checker_checker_assert_2_85 choices (R.observation_phase inputs) (C.final_state result)
 <-> supported true choices inputs result.
Proof. exact (run_iff true). Qed.
Theorem assertion82: supported false choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_5_82 choices (R.observation_phase inputs) (C.final_state result).
Proof. exact (proj2 assert82_iff). Qed.
Theorem assertion85: supported true choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_2_85 choices (R.observation_phase inputs) (C.final_state result).
Proof. exact (proj2 assert85_iff). Qed.
End Run.
Print Assumptions assertion82.
Print Assumptions assertion85.
Print Assumptions assert82_iff.
Print Assumptions assert85_iff.
End MemoryWidthScope.
