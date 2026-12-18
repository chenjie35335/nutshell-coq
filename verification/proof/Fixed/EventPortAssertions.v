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
 MemoryAssertion ReferenceEventPayload EventPortGuard EventPortSignals EventPortPriority EventPortHistory EventPortDelay.
Module EventPortAssertions.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane EventPortPriority.EventPortPriority
 EventPortHistory.EventPortHistory ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table.
Definition wb s := is_zero (Store.acc 8856%num s)=false.
Definition opcode s := exists instruction:bits, size instruction = 32 /\ Store.acc 8408%num s=zext 32 instruction.
Definition instruction_issue s := wb s /\ opcode s.
Definition fetch (_:fault) s := is_zero (Store.acc 75730%num s)=false.
Definition any_issue (_:Store.t):Prop:=True.
Definition any_report (_:fault) (_:Store.t):Prop:=True.
Definition evidence f (issue:Store.t->Prop) (report:fault->Store.t->Prop) s :=
 Store.acc 76623%num s=[::raised f] /\ Store.acc 13846%num s=[::raised f] /\
 Store.acc 76933%num s=from_nat 64 (cause f) /\ is_zero (Store.acc 11610%num s)=false /\
 (raised f -> report f s) /\
 (raised f -> exists ex, issue ex /\ (wb ex ->
   Store.acc 76614%num s=Store.acc 8988%num s /\
   Store.acc 76612%num s=C.fit (Fuint 64) (Store.acc 8408%num ex) /\
   Store.acc 8989%num s=C.fit (Fuint 64) (Store.acc 8408%num ex))).
Lemma observe choices inputs result issue report : generated_lo_run choices inputs=Some result ->
 supported choices inputs issue report -> exists f state te,
 S.snapshot choices (R.observation_phase inputs) (C.final_state result) state te /\
 evidence f issue report (C.current_values state).
Proof.
 move=> Run Scope.
 have [f [k [older [i0 [s0 [i1 [s1 [i2 [v [w [u H]]]]]]]]]]]:=window choices inputs result issue report Run Scope.
 have [Front [E [W [Valid [Trap [Source Dest]]]]]]:=H.
 have [DUT Cause]:=EventPortDelay.EventPortDelay.valid_and_cause v w u f Front E W.
 have [state [te Snap]]:=S.observed choices inputs result Run.
 exists f,state,te. split;first exact Snap.
 have Root:=view_root u. rewrite (S.root Snap) in Root. rewrite (Some_inj Root).
 split;first exact DUT. split.
 - have Y:=EventPortSignals.EventPortSignals.valid (PCPortRegisters.PCPortRegisters.snap u).
   unfold lane_store in Valid,Trap. by rewrite Y Valid Trap.
 split;first exact Cause. split;first exact Valid. split;first exact Dest.
 move=> Active. exists (lane_store v). split;first exact (Source Active). move=> Fire.
 split;last exact (EventPortDelay.EventPortDelay.instruction v w u Fire).
 change (Store.acc 76614%num (lane_store u)=Store.acc 8988%num (lane_store u)).
 rewrite (EventPortDelay.EventPortDelay.pc v w u)
   (CommitPCContract.CommitPCContract.commit_pc_two_views _ _ _ _ _ _ _ _ w u).
 have Capture:=WBUPCContract.WBUPCContract.wbu_pc_two_views _ _ _ _ _ _ _ _ v w Fire.
 unfold lane_store in Capture. by rewrite /lane_store
   (path_value (PCPortRegisters.PCPortRegisters.snap w) _ _ _ _ PCPortQueue.PCPortQueue.wb)
   Capture (path_value (PCPortRegisters.PCPortRegisters.snap v) _ _ _ _ PCPortQueue.PCPortQueue.execute) !fit_idempotent.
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
 generated_lo_run choices inputs=Some result -> supported choices inputs instruction_issue fetch ->
 lo_assert_backend_wbu_checker_checker_assert_81_6 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Scope. have [f [state [te [Snap E]]]]:=observe _ _ _ _ _ Run Scope.
 apply (from_sources Snap route_event_exceptionInst ltac:(by left)).
 move=> On. have Act:=active Snap f _ _ event_exceptionInst 9947%num Logic.eq_refl E On.
 have [_ [Ref [_ [Valid [Status Issued]]]]]:=E.
 have [ex [[Fire [inst [Len Src]]] Capture]]:=Issued Act.
 have [_ [DUT Next]]:=Capture Fire.
 have Live : is_zero (Store.acc 13846%num (C.current_values state))=false by rewrite Ref Act.
 change (C.fit (Fuint 64) (Store.acc 76612%num (C.current_values state))=
     C.fit (Fuint 64) (Store.acc 13842%num (C.current_values state))).
 rewrite DUT (ReferenceEventPayload.ReferenceEventPayload.instruction_when_valid Snap Live)
   (EventPortSignals.EventPortSignals.instruction Snap Valid (Status Act)) Next Src (truncation _ Len).
 reflexivity.
Qed.
Lemma arch_pc choices inputs result state :
 generated_lo_run choices inputs=Some result -> PCPortHistory.PCPortHistory.supported choices inputs ->
 C.state_at [::] (C.final_state result)=Some state ->
 Store.acc 8988%num (C.current_values state)=Store.acc 11601%num (C.current_values state).
Proof.
 move=> Run [f [t [j [i [w [pc [a [b [c [len [canon track]]]]]]]]]]] Root.
 have Hist:=PCPortHistory.PCPortHistory.run f t j i w pc a b c choices inputs result Run track.
 rewrite len in Hist. have [prev [sample [v [_ [[_ [_ [_ [_ FinalPC]]]] [Now _]]]]]]:=Hist.
 rewrite (view_root v) in Root. rewrite -(Some_inj Root).
 change (Store.acc 8988%num (lane_store v)=Store.acc 11601%num (lane_store v)).
 by rewrite (FinalPC Logic.eq_refl) (Now (ltn0Sn _)) (PCPortHistory.PCPortHistory.signed _ canon).
Qed.
Theorem assertion7 choices inputs result :
 generated_lo_run choices inputs=Some result -> supported choices inputs wb any_report ->
 PCPortHistory.PCPortHistory.supported choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_80_7 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Scope PC. have [f [state [te [Snap E]]]]:=observe _ _ _ _ _ Run Scope.
 apply (from_sources Snap route_event_exceptionPC ltac:(right;by left)).
 move=> On. have Act:=active Snap f _ _ event_exceptionPC 9950%num Logic.eq_refl E On.
 have [_ [Ref [_ [_ [_ Issued]]]]]:=E.
 have [ex [Fire Capture]]:=Issued Act. have [DUT _]:=Capture Fire.
 have Live : is_zero (Store.acc 13846%num (C.current_values state))=false by rewrite Ref Act.
 change (C.fit (Fuint 64) (Store.acc 76614%num (C.current_values state))=
     C.fit (Fuint 64) (Store.acc 13843%num (C.current_values state))).
 by rewrite DUT (arch_pc _ _ _ _ Run PC (S.root Snap))
  (ReferenceEventPayload.ReferenceEventPayload.pc_when_valid Snap Live)
  (path_value Snap _ _ _ _ PCPortReference.PCPortReference.arch_chain) !fit_idempotent.
Qed.
Print Assumptions assertion10.
Print Assumptions assertion6.
Print Assumptions assertion7.
End EventPortAssertions.
