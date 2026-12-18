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
From NutFixed Require Import CSRPortResetWarm EventPortCommitRegisters EventPortCommit RFPortJointMode RFPortJointCycle RFPortJointWritePulse.
Module RFJointActive.
Import EventPortCommitRegisters.EventPortCommitRegisters.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Lemma nil_log choices initial xs states :
 logged choices initial xs states [::] -> states=initial.
Proof. move=> Log. remember [::] as empty eqn:Eq in Log. destruct Log;first reflexivity. have Absurd:=f_equal (@size Store.t) Eq. discriminate Absurd. Qed.
Lemma initial_bank choices input start xs states s b :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] input true=Some start ->
 logged choices start xs states [::s] -> Store.acc (reg b) s=[::false].
Proof.
 move=> Init Log.
 have [p [prev [i [v [Rest [E _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have Same:=nil_log _ _ _ _ Rest. subst prev.
 have [st [Root [_ Z]]]:=CSRPortResetWarm.CSRPortResetWarm.initial _ _ _ b Init.
 by rewrite E (carry v _ st Root) Z.
Qed.
Definition valid s:=is_zero (Store.acc 11610%num s)=false.
Definition fired x:=is_zero (Store.acc 8856%num x)=false.
Definition current rule e u past :=
 match past with
 | w::x::older=> valid u -> fired x -> RFCommit.owner (x::older)=Some x ->
   Store.acc 75994%num x=[::true] -> RFJoint.aligned_step rule e u (w::x::older)
 | _=>True
 end.
Lemma step rule e choices input start xs states u past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] input true=Some start ->
 logged choices start xs states (u::past) ->
 current rule e u past -> RFJoint.aligned_step rule e u past.
Proof.
 move=> Init Log Req.
 have [p [prev [i [v [Rest [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have Live:=EventPortCommit.EventPortCommit.from_reference (RFStorage.snapshot v).
 destruct past as [|w tail].
 - have Cold:=initial_bank _ _ _ _ _ _ ValidCommit Init Log.
   change (selected e u=None). unfold selected.
   case E:(is_zero (Store.acc 11610%num u));first reflexivity.
   rewrite U in E,Cold. cbn [reg] in Cold. have Bad:=Live E. by rewrite Cold in Bad.
 - have [p1 [prev1 [i1 [wv [Rest1 [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Rest.
   case E:(is_zero (Store.acc 11610%num u)).
   + left. split;first by rewrite /selected E.
     unfold wrote. case Run:(is_zero (Store.acc 8544%num w));last reflexivity.
     case WE:(is_zero (Store.acc 8429%num w));first reflexivity.
     rewrite W in Run,WE. have Bad:=RFJointWritePulse.next_commit wv v Run WE.
     rewrite U in E. by rewrite E in Bad.
   + destruct tail as [|x older].
     * have Cold:=initial_bank _ _ _ _ _ _ ValidWB Init Rest.
       rewrite U in E. rewrite W in Cold.
       have A:=RFStorage.snapshot wv.
       have D:=live wv ValidCommit v (wire A _ _ (proj2 RFJointWritePulse.types)) (Live E).
       change (is_zero (C.fit (Fuint 1) (Store.acc 8321%num (lane_store wv)))=false) in D.
       unfold lane_store in D,Cold. cbn [reg] in Cold.
       by rewrite (path_value A _ _ _ _ EventPortCommit.EventPortCommit.wb_valid) Cold in D.
     * have [p2 [prev2 [i2 [xv [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Rest1.
       have Ev:=E. rewrite U in Ev.
       have [Fire Active]:=EventPortCommit.EventPortCommit.commit_capture xv wv v Ev.
       apply (Req E).
       -- rewrite X. exact Fire.
       -- rewrite X. cbn [RFCommit.owner]. by rewrite Fire.
       -- rewrite X. exact Active.
Qed.
Fixpoint prefix rule e stores :=
 match stores with
 | [::]=>True
 | u::past=>prefix rule e past /\
    (is_zero (Store.acc 8544%num u)=true -> is_zero (Store.acc 10430%num u)=true -> current rule e u past)
 end.
Lemma prior rule choices input start xs states stores e :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] input true=Some start ->
 logged choices start xs states stores -> prefix rule e stores -> RFJoint.controls rule e stores.
Proof.
 move=> Init Log. induction Log as [|p old past i now st Tail IH Eval Root];first by move=> _.
 move=> [Before End]. split;first exact (IH Before).
 move=> Run Free. exact (step rule e _ _ _ _ _ _ _ Init (RFObservation.append _ _ _ _ _ _ _ _ Tail Eval Root) (End Run Free)).
Qed.
Local Notation observation:=LoFormalCircuit.LoFormalCircuit.observation_phase.
Definition supported rule choices inputs result :=
 forall e, List.In e lanes -> forall st stores, C.state_at [::] (C.final_state result)=Some st ->
 actual_log choices inputs result stores ->
 enabled (target (path e)) choices (observation inputs) st ->
 (forall lane, List.In lane lanes -> prefix rule lane (behead stores)) /\
 current rule e (C.current_values st) (behead stores).
Theorem discharge rule choices inputs result :
 supported rule choices inputs result -> RFJointCycle.supported rule choices inputs result.
Proof.
 move=> Req e Member st stores Root Actual On.
 have [Before Last]:=Req e Member st stores Root Actual On.
 have [start [Init Log]]:=Actual. unfold ProtocolRun.initial_run in Init.
 destruct stores as [|u past].
 - have Same:=nil_log _ _ _ _ Log.
   have [st0 [R0 [Cold _]]]:=CSRPortResetWarm.CSRPortResetWarm.initial _ _ _ ValidCommit Init.
   rewrite -Same Root in R0. have Eq:=Some_inj R0. subst st0.
   have [st1 [te Snap]]:=S.evaluated _ _ _ _ _ _ Init.
   have R1:=S.root Snap. rewrite -Same Root in R1. have E1:=Some_inj R1. subst st1.
   split;first exact (fun _ _=>Logic.I).
   change (selected e (C.current_values st)=None). unfold selected.
   cbn [reg] in Cold. case E:(is_zero _);first reflexivity.
   have Bad:=EventPortCommit.EventPortCommit.from_reference Snap E. by rewrite Cold in Bad.
 - have [p [prev [i [v [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   have State:=view_root v. rewrite Root in State. have Same:=Some_inj State.
   split;first exact (fun lane H=>prior _ _ _ _ _ _ _ _ Init Tail (Before lane H)).
   rewrite Same in Last |- *. subst u. exact (step _ _ _ _ _ _ _ _ _ Init Log Last).
Qed.
Print Assumptions discharge.
End RFJointActive.
