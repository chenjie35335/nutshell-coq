From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerSnapshot CheckerRows CheckerWiring CheckerRoutes
 TLBExecution WBUPCContract CommitPCContract PCPortQueue PCPortRegisters PCPortHistory PCPortReference
 MemoryAssertion ReferenceEventPayload EventPortGuard EventPortSignals EventPortVector EventPortWindow EventPortDelay
 EventPortOrigin EventPortReferenceVector.
Module EventPortCombined.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane EventPortVector.EventPortVector EventPortReferenceVector.EventPortReferenceVector
 EventPortWindow.EventPortWindow ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table.
Definition opcode s := exists instruction:bits, size instruction = 32 /\ Store.acc 8408%num s=zext 32 instruction.

Definition fetch (_:mask) s := is_zero (Store.acc 75730%num s)=false.
Definition any_issue (_:Store.t):Prop:=True.
Definition any_report (_:mask) (_:Store.t):Prop:=True.
Definition evidence f (issue:Store.t->Prop) (report:mask->Store.t->Prop) s :=
 Store.acc 76623%num s=[::raised f] /\ Store.acc 13846%num s=[::raised f] /\
 (raised f -> Store.acc 76933%num s=from_nat 64 (cause f)) /\ is_zero (Store.acc 11610%num s)=false /\
 (raised f -> report f s) /\
 (raised f -> exists ex, issue ex /\
   Store.acc 76612%num s=C.fit (Fuint 64) (Store.acc 8408%num ex) /\
   Store.acc 8989%num s=C.fit (Fuint 64) (Store.acc 8408%num ex)).
Lemma observe choices inputs result issue report : generated_lo_run choices inputs=Some result ->
 supported choices inputs issue report -> exists f state te,
 S.snapshot choices (R.observation_phase inputs) (C.final_state result) state te /\
 evidence f issue report (C.current_values state).
Proof.
 move=> Run Scope.
 have [f [k [older [i0 [s0 [i1 [s1 [i2 [v [w [u H]]]]]]]]]]]:=window choices inputs result issue report Run Scope.
 have [DUT [Cause [Fire [Valid [Trap [Source Dest]]]]]]:=H.

 have [state [te Snap]]:=S.observed choices inputs result Run.
 exists f,state,te. split;first exact Snap.
 have Root:=view_root u. rewrite (S.root Snap) in Root. rewrite (Some_inj Root).
 split;first exact DUT. split.
 - have Y:=EventPortSignals.EventPortSignals.valid (PCPortRegisters.PCPortRegisters.snap u).
   unfold lane_store in Valid,Trap. by rewrite Y Valid Trap.
 split;first exact Cause. split;first exact Valid. split;first exact Dest.
 move=> Active. exists (lane_store v). split;first exact (Source Active). exact (EventPortDelay.EventPortDelay.instruction v w u Fire).
Qed.
Lemma active {choices phase states state te} (snap:S.snapshot choices phase states state te)
 f issue report r guard : enable r=MemoryAssertion.MemoryAssertion.enable 9948%num guard ->
 evidence f issue report (C.current_values state) -> enabled r choices phase state -> raised f.
Proof.
 move=> Shape [D [R1 _]] On. case A:(raised f);first done. rewrite A in D,R1.
 exfalso. exact (EventPortGuard.EventPortGuard.disabled choices phase state r guard Shape
   (EventPortGuard.EventPortGuard.off snap D R1) On).
Qed.
Theorem assertion10 choices inputs result :
 generated_lo_run choices inputs=Some result -> supported choices inputs any_issue any_report ->
 lo_assert_backend_wbu_checker_checker_assert_77_10 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Scope. have [f [state [te [Snap [D [R1 _]]]]]]:=observe _ _ _ _ _ Run Scope.
 apply (from_sources Snap route_event_valid ltac:(do 4 right;by left)).
 move=> _. change (C.fit (Fuint 1) (Store.acc 76623%num (C.current_values state))=
     C.fit (Fuint 1) (Store.acc 13846%num (C.current_values state))). by rewrite D R1.
Qed.
Lemma truncation word : size word = 32 ->
 C.fit (Fuint 32) (extract 31 0 (C.fit (Fuint 64) (zext 32 word)))=word.
Proof.
 move=> Size. rewrite (fit_at_width 64 (zext 32 word) ltac:(by rewrite size_zext Size)).
 have X : extract 31 0 (zext 32 word)=word.
 { rewrite -(low_as_extract _ (erefl true:0<32)). by rewrite -{1}Size low_zext. }
 by rewrite X (fit_at_width _ _ Size).
Qed.
Theorem assertion6 choices inputs result :
 generated_lo_run choices inputs=Some result -> supported choices inputs opcode fetch ->
 lo_assert_backend_wbu_checker_checker_assert_81_6 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Scope. have [f [state [te [Snap E]]]]:=observe _ _ _ _ _ Run Scope.
 apply (from_sources Snap route_event_exceptionInst ltac:(by left)).
 move=> On. have Act:=active Snap f _ _ event_exceptionInst 9947%num Logic.eq_refl E On.
 have [_ [Ref [_ [Valid [Status Issued]]]]]:=E.
 have [ex [[inst [Len Src]] [DUT Next]]]:=Issued Act.
 have Live : is_zero (Store.acc 13846%num (C.current_values state))=false by rewrite Ref Act.
 change (C.fit (Fuint 64) (Store.acc 76612%num (C.current_values state))=
     C.fit (Fuint 64) (Store.acc 13842%num (C.current_values state))).
 rewrite DUT (ReferenceEventPayload.ReferenceEventPayload.instruction_when_valid Snap Live)
   (EventPortSignals.EventPortSignals.instruction Snap Valid (Status Act)) Next Src (truncation _ Len).
 reflexivity.
Qed.
Theorem assertion7 choices inputs result :
 generated_lo_run choices inputs=Some result -> supported choices inputs any_issue any_report ->
 EventPortOrigin.EventPortOrigin.supported choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_80_7 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Scope PC. have [f [state [te [Snap E]]]]:=observe _ _ _ _ _ Run Scope.
 apply (from_sources Snap route_event_exceptionPC ltac:(right;by left)).
 move=> On. have Act:=active Snap f _ _ event_exceptionPC 9950%num Logic.eq_refl E On.
 have [_ [Ref _]]:=E.
 have Live : is_zero (Store.acc 13846%num (C.current_values state))=false by rewrite Ref Act.
 change (C.fit (Fuint 64) (Store.acc 76614%num (C.current_values state))=
     C.fit (Fuint 64) (Store.acc 13843%num (C.current_values state))).
 by rewrite (EventPortOrigin.EventPortOrigin.at_ex _ _ _ _ Run PC (S.root Snap))
  (ReferenceEventPayload.ReferenceEventPayload.pc_when_valid Snap Live)
  (path_value Snap _ _ _ _ PCPortReference.PCPortReference.arch_chain) !fit_idempotent.
Qed.
Theorem assertion8 choices inputs result :
 generated_lo_run choices inputs=Some result -> supported choices inputs any_issue report ->
 lo_assert_backend_wbu_checker_checker_assert_79_8 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Scope. have [f [state [te [Snap E]]]]:=observe _ _ _ _ _ Run Scope.
 apply (from_sources Snap route_event_cause ltac:(do 2 right;by left)).
 move=> On. have Act:=active Snap f _ _ event_cause 9952%num Logic.eq_refl E On.
 have [_ [Ref [DUT [Valid [Given _]]]]]:=E.
 have Live : is_zero (Store.acc 13846%num (C.current_values state))=false by rewrite Ref Act.
 have Trap : is_zero (Store.acc 19315%num (C.current_values state))=false.
 { rewrite (EventPortSignals.EventPortSignals.valid Snap) Valid in Live.
   case T:(is_zero (Store.acc 19315%num (C.current_values state)));last reflexivity.
   by rewrite T in Live. }
 have [Flags XL]:=Given Act.
 change (C.fit (Fuint 64) (Store.acc 76933%num (C.current_values state))=
     C.fit (Fuint 64) (Store.acc 13844%num (C.current_values state))).
 rewrite (DUT Act) (ReferenceEventPayload.ReferenceEventPayload.cause_when_valid Snap Live).
 case Z:(is_zero (Store.acc 19152%num (C.current_values state))) in XL *;
   move: XL=> [D [Small Wide]].
 - by rewrite (machine Snap _ Flags Valid Trap D Small Wide) fitted_twice.
 - by rewrite (supervisor Snap _ Flags Valid Trap D Small Wide) fitted_twice.
Qed.
Print Assumptions assertion8.
Print Assumptions assertion10.
Print Assumptions assertion6.
Print Assumptions assertion7.
End EventPortCombined.
