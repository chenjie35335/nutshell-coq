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
From NutFixed Require Import RFPortForwardOperands RFPortForwardBank RFPortForwardLedger
 RFPortForwardEX RFPortForwardDependency RFPortForwardSchedule RFPortForwardDestCapture.
Module RFForwardHazard.
Import RFForwardOperands RFForwardLedger.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Definition number right issue := to_nat (Store.acc (RFForwardBank.src right) issue).
Definition running s := is_zero (Store.acc 8544%num s)=true.
(* A nonzero source may use the next surviving EX result, the concurrent
   writeback, or its bank if no intervening write has changed that source. *)
Definition eligible right issue newer :=
 let i:=number right issue in
 if i==0 then True
 else if ex right issue then
   exists after hold, newer=hold++[::after] /\ List.Forall (quiet i) hold /\
    RFForwardEX.survives issue after /\ running after /\ (~~is_zero (Store.acc 8429%num after))=true
 else if wb right issue then List.Forall (quiet i) newer /\ running issue
 else List.Forall (quiet i) newer /\ quiet i issue.
Lemma destination choices initial xs states after issue past :
 logged choices initial xs states (after::issue::past) ->
 RFForwardEX.survives issue after ->
 Store.acc 8427%num after=Store.acc 8419%num issue.
Proof.
 move=> Log [Capture _].
 have [py [sy [iy [wy [Tail [Y _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [px [sx [ix [vx [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 subst after. subst issue. exact (RFPortForwardDestCapture.RFPortForwardDestCapture.destination vx wy Capture).
Qed.
Theorem resolve choices initial xs states newer issue tail right :
 logged choices initial xs states (newer++issue::tail) ->
 eligible right issue newer -> RFForwardSchedule.control right issue (number right issue) newer.
Proof.
 move=> Log.
 have [p [prev Suffix]]:=RFProduct.suffix _ _ _ _ _ Log newer (issue::tail) Logic.eq_refl.
 have [py [old [iy [v [_ [_ [st [te [Snap Eq]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Suffix.
 have E:=RFForwardDependency.selected Snap right true.
 have W:=RFForwardDependency.selected Snap right false.
 cbn zeta in E,W. rewrite Eq in E. rewrite Eq in W.
 change (ex right issue=true -> (number right issue==0)=false /\
   to_nat (Store.acc 8419%num issue)=number right issue /\ (~~is_zero (Store.acc 81261%num issue))=true) in E.
 change (wb right issue=true -> (number right issue==0)=false /\
   to_nat (Store.acc 8427%num issue)=number right issue /\
   (~~is_zero (Store.acc 8429%num issue))=true) in W.
 rewrite /eligible /RFForwardSchedule.control /RFForwardSchedule.dispatch.
 case Z:(number right issue==0).
 - move=> _. split.
   + case H:(ex _ _);last reflexivity. have V:=proj1 (E H). by rewrite Z in V.
   + case H:(wb _ _);last reflexivity. have V:=proj1 (W H). by rewrite Z in V.
 - case H:(ex _ _).
   + move=> [after [hold [Split [No [Edge [Live En]]]]]].
     exists after,hold. split; first exact Split. split; first exact No. split; first exact Edge.
     subst newer. rewrite -catA in Log.
     have [q [prev2 Adj]]:=RFProduct.suffix _ _ _ _ _ Log hold (after::issue::tail) Logic.eq_refl.
     have D:=destination _ _ _ _ _ _ _ Adj Edge. have [_ [Match _]]:=E H.
     unfold running in Live. by rewrite /wrote D Live En Match eqxx.
   + case G:(wb _ _);last by [].
     move=> [No Live]. split;first exact No.
     have [_ [Match En]]:=W G. unfold running in Live. by rewrite /wrote Live En Match eqxx.
Qed.
Print Assumptions resolve.
End RFForwardHazard.
