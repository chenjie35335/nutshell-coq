From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 ActualEdgeSnapshot CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRPortEntryRegister CSRPortResetWarm CSRPortResetFacts.
From NutFixed Require Import CSRPortModeTime CSRPortModeDriver CSRPortModeLogic CSRPortModeRegisters.
From NutFixed Require Import CSRPortReturnActive CSRPortUnitRetire CSRPortTrapPulse CSRPortModeConditions
 FixedCSRForeignBindings CSRPortAlternate CSRPortReturnTest EventPortSources EventPortVector.
Module CSRPortEventCold.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortModeTime.CSRPortModeTime CSRPortModeLogic.CSRPortModeLogic CSRPortReturnActive.CSRPortReturnActive
 FixedCSRForeignBindings.FixedCSRForeignBindings CSRPortAlternate.CSRPortAlternate CSRPortReturnTest.CSRPortReturnTest
 EventPortVector.EventPortVector EventPortSources.EventPortSources.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma exclusive s : encoded s test45344=true -> encoded s test45115=false.
Proof.
 unfold encoded. move/eqP=> H.
 have E:padded (FixedCSRForeignBindings.FixedCSRForeignBindings.mask test45115)=padded (FixedCSRForeignBindings.FixedCSRForeignBindings.mask test45344) by reflexivity.
 rewrite E -H. reflexivity.
Qed.
Lemma distinct {choices phase states st te} (snap:S.snapshot choices phase states st te) :
 let y:=C.current_values st in ss y=true -> active y 45115%num=false.
Proof.
 move=> y. have [Machine Supervisor]:=commands snap.
 move/andP=> [Sret _]. unfold active,y in Sret |- *.
 rewrite Supervisor in Sret. rewrite Machine.
 case E:(encoded (C.current_values st) test45344) in Sret;last discriminate.
 by rewrite (exclusive _ E).
Qed.
Definition facts (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) x y :=
 (active y 11610%num=true -> active x 76042%num=false) /\
 (active y 11610%num=false -> active x 76042%num=false -> idle x) /\
 (ss y=true -> active y 45115%num=false) /\
 (CSRPortTrapPulse.CSRPortTrapPulse.alignment x y ->
   active x 77895%num=(active y 11610%num && active y 19315%num) /\
   (active y 11610%num=true -> Store.acc 77856%num x=[::false])) /\
 active y 19315%num=raised (physical y).
Theorem actual choices inputs result :
 generated_lo_run choices inputs=Some result -> windows choices inputs facts.
Proof.
 move=> Run start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have SV:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 split.
 - move=> Live. rewrite (proj1 (sampled v _ _ Run Split EX)).
   destruct xs;last reflexivity.
   change (Some start=Some older) in Trace. have Eq:=Some_inj Trace. subst older.
   have Off:=proj2 (startup v w u _ Init EX Mid). by rewrite Off in Live.
 split.
 - move=> Live Clear. apply (quiet SV).
 have MidSample:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs = cat (rcons xs i0) (i1::i2::rest).
 { by rewrite Split -cats1 -mathcomp.ssreflect.seq.catA. }
 have [Next [MidAt _]]:=timing _ _ _ _ _ _ Run MidSample.
 have Low:C.lookup 2%num i1=Some [::false].
 { rewrite MidAt. have L:=ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run _ Next.
   rewrite size_rcons in L |- *. exact L. }
 unfold ready,active. case E:(is_zero (Store.acc 76041%num (C.current_values (view_state v))));first reflexivity.
 have Contr:=CSRPortUnitRetire.CSRPortUnitRetire.forward v w u Clear Mid Low E.
 by rewrite Live in Contr.
 split;first exact (distinct SU).
 split;last exact (reference_decision SU).
 move=> Align. split;first exact (CSRPortTrapPulse.CSRPortTrapPulse.transfer v w u Align).
 move=> Live. have [_ Capt]:=EventPortCommit.EventPortCommit.commit_capture v w u (negbTE Live).
 have Armed:active (lane_store v) 75994%num=true by rewrite /active Capt.
 exact (CSRPortModeConditions.CSRPortModeConditions.quiet SV (proj1 (proj2 Align Armed))).
Qed.
Print Assumptions actual.
End CSRPortEventCold.
