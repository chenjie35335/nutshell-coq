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
 MemoryAssertion ReferenceEventPayload EventPortGuard EventPortSignals EventPortPriority EventPortHistory EventPortDelay EventPortAssertions EventPortCause.
Module EventPortCauseAssertion.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane EventPortPriority.EventPortPriority
 EventPortHistory.EventPortHistory EventPortAssertions.EventPortAssertions EventPortCause.EventPortCause.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table TE.vtyp.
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
 rewrite DUT (ReferenceEventPayload.ReferenceEventPayload.cause_when_valid Snap Live).
 case Z:(is_zero (Store.acc 19152%num (C.current_values state))) in XL *;
   move: XL=> [D [Small Wide]].
 - by rewrite (machine Snap _ Flags Valid Trap D Small Wide) fitted_twice.
 - by rewrite (supervisor Snap _ Flags Valid Trap D Small Wide) fitted_twice.
Qed.
Print Assumptions assertion8.
End EventPortCauseAssertion.
