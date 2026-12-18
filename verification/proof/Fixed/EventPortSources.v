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
From NutProof Require Import LoRunObservation.
From NutFixed Require Import EventPortCombined EventPortShared.
Module EventPortSources.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane EventPortVector.EventPortVector
 EventPortReferenceVector.EventPortReferenceVector EventPortCombined.EventPortCombined
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module W:=EventPortWindow.EventPortWindow.
Module Shared:=EventPortShared.EventPortShared.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table.
(* Source flags are indexed by the architectural cause code. Access faults
   1, 5, 7 are tied low by this reference; 10, 14 have no priority slot. *)
Definition physical s := Mask
  (~~is_zero (Store.acc 70270%num s))
  false
  (~~is_zero (Store.acc 65837%num s))
  (~~is_zero (Store.acc 65822%num s))
  (~~is_zero (Store.acc 70649%num s))
  false
  (~~is_zero (Store.acc 70629%num s))
  false
  (~~is_zero (Store.acc 70621%num s))
  (~~is_zero (Store.acc 70614%num s))
  false
  (~~is_zero (Store.acc 70608%num s))
  (~~is_zero (Store.acc 65828%num s))
  (~~is_zero (Store.acc 72336%num s))
  false
  (~~is_zero (Store.acc 70675%num s)).
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma actual_flags : flags (physical s) s.
Proof.
 have [One [Seven Five]]:=Shared.access_clear snap.
 unfold flags, physical. cbn [b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15].
 by rewrite !negbK One Seven Five;repeat split.
Qed.
Theorem reference_decision : ~~is_zero (Store.acc 19315%num s)=raised (physical s).
Proof.
 have Eq:=Shared.shared snap.
 change (~~is_zero (Store.acc 19315%num s)=(~~is_zero (Store.acc 65822%num s)) || ((~~is_zero (Store.acc 65828%num s)) || ((~~is_zero (Store.acc 65834%num s)) || ((~~is_zero (Store.acc 65837%num s)) || ((~~is_zero (Store.acc 70270%num s)) || ((~~is_zero (Store.acc 70608%num s)) || ((~~is_zero (Store.acc 70614%num s)) || ((~~is_zero (Store.acc 70621%num s)) || ((~~is_zero (Store.acc 70629%num s)) || ((~~is_zero (Store.acc 70649%num s)) || ((~~is_zero (Store.acc 70675%num s)) || ((~~is_zero (Store.acc 72336%num s)) || ((~~is_zero (Store.acc 75862%num s)) || ((~~is_zero (Store.acc 75864%num s)) || false)))))))))))))) in Eq.
 have [One [Seven Five]]:=Shared.access_clear snap.
 rewrite Eq One Seven Five.
 unfold raised,vector,physical. cbn [foldr b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15].
 case: (~~is_zero (Store.acc 65822%num s));first by rewrite ?orTb ?orbT.
 case: (~~is_zero (Store.acc 65828%num s));first by rewrite ?orTb ?orbT.
 case: (~~is_zero (Store.acc 65837%num s));first by rewrite ?orTb ?orbT.
 case: (~~is_zero (Store.acc 70270%num s));first by rewrite ?orTb ?orbT.
 case: (~~is_zero (Store.acc 70608%num s));first by rewrite ?orTb ?orbT.
 case: (~~is_zero (Store.acc 70614%num s));first by rewrite ?orTb ?orbT.
 case: (~~is_zero (Store.acc 70621%num s));first by rewrite ?orTb ?orbT.
 case: (~~is_zero (Store.acc 70629%num s));first by rewrite ?orTb ?orbT.
 case: (~~is_zero (Store.acc 70649%num s));first by rewrite ?orTb ?orbT.
 case: (~~is_zero (Store.acc 70675%num s));first by rewrite ?orTb ?orbT.
 case: (~~is_zero (Store.acc 72336%num s));first by rewrite ?orTb ?orbT.
 reflexivity.
Qed.
End Runtime.
(* The exception decision is derived from the per-cause relation even for
   quiet commits. The EX input and destination correspond across two edges. *)
Definition conditions f total (issue:Store.t->Prop) (extra:Store.t->Prop) phase states :=
 match phase with
 | F.Initial => True
 | F.Cycle k => forall state, C.state_at [::] states=Some state ->
   let v:=C.current_values state in
   (k.+3 = total -> Store.acc 78466%num v=vector f /\ is_zero (Store.acc 78542%num v)=true /\
      (raised f -> issue v)) /\
   (k.+1 = total -> is_zero (Store.acc 11610%num v)=false /\
      physical v=f /\ (raised f -> extra v))
 end.
Definition supported choices inputs issue extra :=
 3 < R.input_count inputs /\ exists f,
 P.assumptions_along generated_lo_circuit choices inputs (conditions f (R.input_count inputs) issue extra).
Definition destination s :=
 if is_zero (Store.acc 19152%num s) then
   is_zero (Store.acc 19320%num s)=true /\ is_zero (Store.acc 19328%num s)=true /\ is_zero (Store.acc 19334%num s)=false
 else
   is_zero (Store.acc 19320%num s)=false /\ is_zero (Store.acc 19449%num s)=true /\ is_zero (Store.acc 19455%num s)=false.
Lemma prefix choices inputs result :
 R.run_circuit choices generated_lo_circuit inputs=Some result ->
 exists state te,S.snapshot choices (R.observation_phase inputs) (C.final_state result) state te.
Proof.
 move=> Run. eapply (successful_run_observation choices 0%num [::lo_module_0] inputs result
   (fun phase states => exists state te, S.snapshot choices phase states state te));last exact Run.
 move=> phase previous sample resetting states Evaluation.
 exact (S.evaluated choices phase previous sample resetting states Evaluation).
Qed.
Lemma convert choices inputs issue (extra:Store.t->Prop) (target:mask->Store.t->Prop) :
 (forall f s,flags f s -> extra s -> target f s) ->
 supported choices inputs issue extra -> W.supported choices inputs issue target.
Proof.
 move=> Build [Count [f Along]]. split;first exact Count. exists f.
 move=> j Low High. have H:=Along j Low High.
 cbv zeta in H |- *.
 case E:(R.run_circuit choices generated_lo_circuit (P.prefix_inputs j inputs)) in H *;last exact H.
 have [st [te Snap]]:=prefix _ _ _ E.
 have Flags:=actual_flags Snap. have Decision:=reference_decision Snap.
 have Root:=S.root Snap.
 case D:(R.observation_phase (P.prefix_inputs j inputs)) in H *;first exact I.
 move=> state At. have [Ex Commit]:=H _ At. split;first exact Ex.
 move=> Last. have [Active [Sources X]]:=Commit Last.
 rewrite Root in At. rewrite -(Some_inj At) in Active Sources X *.
 split;first exact Active. split;first by rewrite Decision Sources.
 move=> Raised. apply Build;last exact (X Raised). by rewrite -Sources.
Qed.
Theorem assertion10 choices inputs result :
 generated_lo_run choices inputs=Some result -> supported choices inputs any_issue any_issue ->
 lo_assert_backend_wbu_checker_checker_assert_77_10 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Scope. apply (EventPortCombined.EventPortCombined.assertion10 _ _ _ Run).
 refine (convert _ _ _ _ _ _ Scope). by move=> f s F X.
Qed.
Theorem assertion6 choices inputs result :
 generated_lo_run choices inputs=Some result -> supported choices inputs opcode (fun s=> is_zero (Store.acc 75730%num s)=false) ->
 lo_assert_backend_wbu_checker_checker_assert_81_6 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Scope. apply (EventPortCombined.EventPortCombined.assertion6 _ _ _ Run).
 refine (convert _ _ _ _ _ _ Scope). by move=> f s F X.
Qed.
Theorem assertion7 choices inputs result :
 generated_lo_run choices inputs=Some result -> supported choices inputs any_issue any_issue ->
 EventPortOrigin.EventPortOrigin.supported choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_80_7 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Scope PC. refine (EventPortCombined.EventPortCombined.assertion7 _ _ _ Run _ PC).
 refine (convert _ _ _ _ _ _ Scope). by move=> f s F X.
Qed.
Theorem assertion8 choices inputs result :
 generated_lo_run choices inputs=Some result -> supported choices inputs any_issue destination ->
 lo_assert_backend_wbu_checker_checker_assert_79_8 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Scope. apply (EventPortCombined.EventPortCombined.assertion8 _ _ _ Run).
 refine (convert _ _ _ _ _ _ Scope). by move=> f s F X;split.
Qed.
Print Assumptions reference_decision.
Print Assumptions assertion10.
Print Assumptions assertion6.
Print Assumptions assertion7.
Print Assumptions assertion8.
End EventPortSources.
